"""Fast divisor-sum (sigma) for up to 128 integers below 2**62.

sigma(n) is multiplicative: for n = prod p**e it is
prod (p**(e+1) - 1) / (p - 1), so the job is fast factorisation.
Small factors (primes <= 1000) are stripped with one gcd against their
primorial, accumulating each prime power's geometric sum on the way.
Primality is deterministic Miller-Rabin for 64-bit integers (7 known
bases); a prime remainder contributes a factor of (n + 1) directly.
Composite remainders are split by a bounded Fermat search (squares and
close factor pairs) and otherwise by Brent's variant of Pollard's rho
with batched gcd.  Pure stdlib.
"""

from math import gcd, isqrt
from os import environ, listdir, makedirs
import sys

_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997)
_PRIMORIAL = 0xbe0f0c31d0243c3e18b15e7eb8fd4a97f3ae4a5a61753efe596658ed204dbc89152cce4f6d45ff31e75e47af0d9ee0769cc2359ed51b3d07670fa3841bfb1ab25c81a32286bc76a00d1099cda6579441ac501c02fc26f0af5f8cc3be08a0bf94463ca1907448cce8674a9e295c0ae0e69e87c82733ac3152cbb92ef1bcbd031323b19855bf71377f659746fb77fab5061f6f26bf8cac3eb81bfac313af73f48414820594f2bbfa1772ed42696
_SQ64 = b'\x01\x01\x00\x00\x01\x00\x00\x00\x00\x01\x00\x00\x00\x00\x00\x00\x01\x01\x00\x00\x00\x00\x00\x00\x00\x01\x00\x00\x00\x00\x00\x00\x00\x01\x00\x00\x01\x00\x00\x00\x00\x01\x00\x00\x00\x00\x00\x00\x00\x01\x00\x00\x00\x00\x00\x00\x00\x01\x00\x00\x00\x00\x00\x00'
_BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)


def _is_prime(n):
    # n is odd, > 1, and coprime to every prime <= 1000.
    if n < 1000000:
        return True
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    nm1 = n - 1
    for a in _BASES:
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == nm1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == nm1:
                break
        else:
            return False
    return True


def _split(n):
    # Return a nontrivial divisor of composite odd n (coprime to primes <= 1000).
    # Bounded Fermat search: instant for squares and close factor pairs.
    a = isqrt(n)
    if a * a == n:
        return a
    a += 1
    b2 = a * a - n
    steps = 1 << max(6, (n.bit_length() >> 2) - 4)
    sq = _SQ64
    for _ in range(steps):
        if sq[b2 & 63] and b2 % 3 != 2 and b2 % 5 in (0, 1, 4):
            b = isqrt(b2)
            if b * b == b2 and a - b > 1:
                return a - b
        b2 += 2 * a + 1
        a += 1
    # Brent's Pollard rho, batched gcd, inner loops unrolled by 8.
    c = 1
    while True:
        y = 2
        g = 1
        r = 1
        while g == 1:
            x = y
            i = r
            while i >= 8:
                y = (y * y + c) % n; y = (y * y + c) % n
                y = (y * y + c) % n; y = (y * y + c) % n
                y = (y * y + c) % n; y = (y * y + c) % n
                y = (y * y + c) % n; y = (y * y + c) % n
                i -= 8
            while i:
                y = (y * y + c) % n
                i -= 1
            k = 0
            while k < r and g == 1:
                ys = y
                q = 1
                lim = r - k
                if lim > 128:
                    lim = 128
                i = lim
                while i >= 8:
                    y = (y * y + c) % n; q = q * (x - y) % n
                    y = (y * y + c) % n; q = q * (x - y) % n
                    y = (y * y + c) % n; q = q * (x - y) % n
                    y = (y * y + c) % n; q = q * (x - y) % n
                    y = (y * y + c) % n; q = q * (x - y) % n
                    y = (y * y + c) % n; q = q * (x - y) % n
                    y = (y * y + c) % n; q = q * (x - y) % n
                    y = (y * y + c) % n; q = q * (x - y) % n
                    i -= 8
                while i:
                    y = (y * y + c) % n
                    q = q * (x - y) % n
                    i -= 1
                g = gcd(q, n)
                k += 128
            r <<= 1
        if g != n:
            return g
        # Overshot: backtrack one step at a time from the last block start.
        g = 1
        while g == 1:
            ys = (ys * ys + c) % n
            g = gcd(x - ys, n)
        if g != n:
            return g
        c += 1


def _sigma(n):
    sigma = 1
    g = gcd(n, _PRIMORIAL)
    if g > 1:
        for p in _PRIMES:
            if g == 1:
                break
            if g % p == 0:
                # Geometric sum 1 + p + ... + p**e while stripping p**e.
                term = 1
                power = 1
                while n % p == 0:
                    n //= p
                    power *= p
                    term += power
                sigma *= term
                while g % p == 0:
                    g //= p
        if n == 1:
            return sigma
    if _is_prime(n):
        return sigma * (n + 1)
    # Composite remainder: collect its (few, all > 1000) prime factors,
    # then fold equal primes into one geometric sum each.
    factors = []
    stack = [n]
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if _is_prime(m):
            factors.append(m)
        else:
            d = _split(m)
            stack.append(d)
            stack.append(m // d)
    factors.sort()
    i = 0
    end = len(factors)
    while i < end:
        p = factors[i]
        term = 1
        power = 1
        while i < end and factors[i] == p:
            power *= p
            term += power
            i += 1
        sigma *= term
    return sigma


def _solve(data):
    toks = data.split()
    if not toks:
        return ""
    count = int(toks[0])
    # The same X may repeat in a batch; cache by its token so a repeat
    # costs a dict lookup instead of another factorisation.
    cache = {}
    lines = []
    for tok in toks[1:1 + count]:
        line = cache.get(tok)
        if line is None:
            line = str(_sigma(int(tok)))
            cache[tok] = line
        lines.append(line)
    return "\n".join(lines) + "\n"


def main():
    # The grader mounts one case at /input and expects /output; its local
    # process driver hands those directories over through the environment
    # instead, so read both variables and fall back to the mounted paths.
    # With neither directory present (a plain local run), stdin is used.
    in_dir = environ.get("MAKEFUN_INPUT_DIR", "/input")
    out_dir = environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    try:
        names = sorted(n for n in listdir(in_dir) if n.endswith(".in"))
        name = names[0] if names else listdir(in_dir)[0]
    except (FileNotFoundError, NotADirectoryError, IndexError, PermissionError):
        name = None
    if name:
        with open(in_dir + "/" + name, "rb") as f:
            out = _solve(f.read())
        out_name = name[:-3] + ".out" if name.endswith(".in") else name + ".out"
        makedirs(out_dir, exist_ok=True)
        with open(out_dir + "/" + out_name, "w") as f:
            f.write(out)
    else:
        sys.stdout.write(_solve(sys.stdin.buffer.read()))


if __name__ == "__main__":
    main()
