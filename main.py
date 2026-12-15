import os
import sys
from math import gcd, isqrt

# Deterministic Miller-Rabin bases for n < 2^64 (base 2 tested first).
BASES = (325, 9375, 28178, 450775, 9780504, 1795265022)
STRIP = 1000


def _primes(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i::i] = b"\x00" * ((limit - i * i) // i + 1)
    return [i for i in range(limit + 1) if sieve[i]]


_PRIMES_5000 = _primes(5000)
PRIMES = [p for p in _PRIMES_5000 if p <= STRIP]
PRIMORIAL = 1
for _p in PRIMES:
    PRIMORIAL *= _p


def _lcm_exp(limit):
    # Exponent of Pollard p-1 stage: lcm(1..limit) as prime powers.
    e = 1
    for p in _PRIMES_5000:
        if p > limit:
            break
        q = p
        while q * p <= limit:
            q *= p
        e *= q
    return e


P1_E1 = _lcm_exp(1000)
P1_E2 = _lcm_exp(5000) // P1_E1


def is_prime(n):
    # Strong test base 2 first (most composites exit here), then the
    # remaining deterministic bases. Below 2^32 bases 2, 7, 61 decide.
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    x = pow(2, d, n)
    if x != 1 and x != n - 1:
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    for a in (7, 61) if n < 4294967296 else BASES:
        if a >= n:
            a %= n
            if a == 0:
                continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def scalar_brent(n, y=2, c=1, x=None, q=1, r=1, k=0):
    # Brent Pollard rho; may resume a walk (anchor x, product q,
    # block size r, offset k inside the block).
    while True:
        if x is None:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
        g = 1
        ys = y
        while k < r:
            ys = y
            lim = 128 if r - k > 128 else r - k
            for _ in range(lim):
                y = (y * y + c) % n
                q = q * (x - y) % n
            g = gcd(q, n)
            k += 128
            if g != 1:
                break
        if g == 1:
            r *= 2
            x = None
            continue
        if g < n:
            return g
        # g == n: replay the last batch step by step
        yy = ys
        for _ in range(130):
            yy = (yy * yy + c) % n
            g = gcd(x - yy, n)
            if g > 1:
                break
        if 1 < g < n:
            return g
        # Walk failed; restart deterministically, next polynomial.
        c += 1
        y = c + 1
        x = None
        q = 1
        r = 1
        k = 0


def _crt(moduli, residues):
    # Moduli pairwise coprime; value with the given residues.
    big_n = 1
    for m in moduli:
        big_n *= m
    total = 0
    for m, a in zip(moduli, residues):
        part = big_n // m
        total += a * part * pow(part, -1, m)
    return big_n, total % big_n


def packed_brent(items, cap=None, state=None):
    # Brent walks for several residuals packed into one walk modulo
    # their product (CRT packing): each step advances every component.
    # Finished components drop out by regrouping the survivors.
    # With cap, stops after about cap iterations and returns survivor
    # states (y, x, q, r, k residues) so the walks can resume later.
    count = len(items)
    result = [0] * count
    alive = list(range(count))
    if state is None:
        big_n = 1
        for v in items:
            big_n *= v
        y, x, q, r, k = 2, None, 1, 1, 0
    else:
        big_n, y, x, q, r, k = state
    iters = 0
    while alive:
        if cap is None and len(alive) == 1:
            i = alive[0]
            n = items[i]
            anchor = None if x is None else x % n
            result[i] = scalar_brent(n, y % n, 1, anchor, q % n, r, k)
            alive = []
            break
        if x is None:
            if cap is not None and iters + r > cap:
                break
            x = y
            for _ in range(r):
                y = (y * y + 1) % big_n
            iters += r
            k = 0
        ys = y
        lim = 128 if r - k > 128 else r - k
        for _ in range(lim):
            y = (y * y + 1) % big_n
            q = q * (x - y) % big_n
        iters += lim
        k += 128
        finished = []
        for i in alive:
            n = items[i]
            g = gcd(q % n, n)
            if g == 1:
                continue
            finished.append(i)
            if g < n:
                result[i] = g
                continue
            # g == n: replay this batch for this component alone
            xi = x % n
            yy = ys % n
            gg = 1
            for _ in range(lim + 2):
                yy = (yy * yy + 1) % n
                gg = gcd(xi - yy, n)
                if gg > 1:
                    break
            if 1 < gg < n:
                result[i] = gg
            else:
                result[i] = scalar_brent(n, 3, 2)
        if finished:
            alive = [i for i in alive if i not in finished]
            if len(alive) >= 2:
                moduli = [items[i] for i in alive]
                try:
                    big_n, y = _crt(moduli, [y % m for m in moduli])
                    _, x = _crt(moduli, [x % m for m in moduli])
                    _, q = _crt(moduli, [q % m for m in moduli])
                except ValueError:
                    # Residuals share a factor: finish them scalar.
                    for i in alive:
                        n = items[i]
                        result[i] = scalar_brent(
                            n, y % n, 1, x % n, q % n, r, k)
                    alive = []
                    break
            if cap is not None and iters >= cap:
                break
            continue
        if k >= r:
            r *= 2
            x = None
        if cap is not None and iters >= cap:
            break
    states = [None] * count
    for i in alive:
        n = items[i]
        anchor = None if x is None else x % n
        states[i] = (y % n, anchor, q % n, r, k)
    return result, states


def resume_packed(items, states):
    # Finish survivor walks that share block size r and offset k.
    if len(items) == 1:
        y, x, q, r, k = states[0]
        return [scalar_brent(items[0], y, 1, x, q, r, k)]
    big_n, y = _crt(items, [s[0] for s in states])
    if states[0][1] is None:
        x = None
    else:
        _, x = _crt(items, [s[1] for s in states])
    _, q = _crt(items, [s[2] for s in states])
    r, k = states[0][3], states[0][4]
    factors, _ = packed_brent(items, None, (big_n, y, x, q, r, k))
    return factors


def p_minus_1(items, stages=2):
    # Staged Pollard p-1 packed over the group: one C pow per stage
    # modulo the product, then a gcd per component. Stage bounds
    # 1000, then 5000. Returns a nontrivial factor or 0 per item.
    big_n = 1
    for v in items:
        big_n *= v
    out = [0] * len(items)
    a = pow(2, P1_E1, big_n)
    for stage in range(stages):
        if stage:
            a = pow(a, P1_E2, big_n)
        pending = False
        for i, n in enumerate(items):
            if out[i]:
                continue
            g = gcd(a % n - 1, n)
            if 1 < g < n:
                out[i] = g
            elif g == n:
                # Both sides smooth for base 2: scalar retry, base 3.
                g3 = gcd(pow(3, P1_E1, n) - 1, n)
                out[i] = g3 if 1 < g3 < n else -1
            else:
                pending = True
        if not pending:
            break
    return out


def solve(numbers):
    answers = [[] for _ in numbers]
    distinct = {}
    for idx, value in enumerate(numbers):
        distinct.setdefault(value, []).append(idx)
    pool = []  # composite items [value, indices, multiplicity, p1_done]

    def classify(n, idxs, mult, p1_done):
        while n > 1:
            if n <= STRIP * STRIP:
                # No factor at or below STRIP remains, so n is prime.
                for idx in idxs:
                    answers[idx].extend([n] * mult)
                return
            root = isqrt(n)
            if root * root == n:
                n = root
                mult *= 2
                continue
            if is_prime(n):
                for idx in idxs:
                    answers[idx].extend([n] * mult)
                return
            pool.append([n, idxs, mult, p1_done])
            return

    for value, idxs in distinct.items():
        n = value
        g = gcd(n, PRIMORIAL)
        if g > 1:
            # g is the product of the distinct prime factors of n
            # that are at most STRIP; extract and divide them out.
            rest = g
            for p in PRIMES:
                if p * p > rest:
                    break
                if rest % p == 0:
                    while rest % p == 0:
                        rest //= p
                    while n % p == 0:
                        n //= p
                        for idx in idxs:
                            answers[idx].append(p)
            if rest > 1:
                while n % rest == 0:
                    n //= rest
                    for idx in idxs:
                        answers[idx].append(rest)
        if n > 1:
            classify(n, idxs, 1, False)

    while pool:
        pool.sort(key=lambda item: item[0].bit_length(), reverse=True)
        group = pool[:4]
        del pool[:4]
        values = [item[0] for item in group]
        factors = [0] * len(group)
        if len(group) == 1:
            factors[0] = scalar_brent(values[0])
        elif values[-1].bit_length() >= 44 and not group[0][3]:
            # Rho screen first (the walk work is kept for survivors),
            # staged p-1 only on survivors, then resume the walks.
            factors, states = packed_brent(values, cap=4096)
            surv = [j for j, f in enumerate(factors) if f == 0]
            if surv:
                stages = 2 if values[surv[-1]].bit_length() >= 50 else 1
                p1 = p_minus_1([values[j] for j in surv], stages)
                rest = []
                for j, f in zip(surv, p1):
                    if f > 0:
                        factors[j] = f
                    else:
                        rest.append(j)
                if rest:
                    try:
                        sub = resume_packed(
                            [values[j] for j in rest],
                            [states[j] for j in rest])
                    except ValueError:
                        sub = []
                        for j in rest:
                            y0, x0, q0, r0, k0 = states[j]
                            sub.append(scalar_brent(
                                values[j], y0, 1, x0, q0, r0, k0))
                    for j, f in zip(rest, sub):
                        factors[j] = f
        else:
            factors, _ = packed_brent(values)
        for item, f in zip(group, factors):
            n, idxs, mult, _ = item
            classify(f, idxs, mult, True)
            classify(n // f, idxs, mult, True)
    return [sorted(a) for a in answers]


def main():
    try:
        names = [name for name in os.listdir("/input")
                  if name.endswith(".in")]
    except OSError:
        names = []
    if names:
        name = names[0]
        with open(os.path.join("/input", name), "rb") as fh:
            data = fh.read().split()
        count = int(data[0])
        numbers = [int(tok) for tok in data[1:1 + count]]
        lines = [" ".join(map(str, fac)) for fac in solve(numbers)]
        with open(os.path.join("/output", name[:-3] + ".out"), "w") as fh:
            fh.write("\n".join(lines) + "\n")
    else:
        data = sys.stdin.buffer.read().split()
        if not data:
            return
        count = int(data[0])
        numbers = [int(tok) for tok in data[1:1 + count]]
        lines = [" ".join(map(str, fac)) for fac in solve(numbers)]
        sys.stdout.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
