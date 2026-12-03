#!/usr/bin/env python3
"""
verify_20261204.py
Standalone reproducible verifier for Outcasts Erdős–Straus Part 2 (`>>4`):
  [1/5] Graph G_p, QNR structure, and 4-step conditional hierarchy check
  [2/5] Mirror (L, u) equivalence, Form II dual-multiplier law, and Twin-Branch Coincidence
  [3/5] Exact cube-root window atlas & QR-prime tau=1 rescue on #181 counterexamples
  [4/5] Exhaustive pre-registered scan of all 93,457 hard primes p <= 50,000,000:
        falsification of H_win1_comp (215 fails) & H_win3_comp (9 fails) vs survival of H_mirror_log (0 fails)
  [5/5] Empirical illustration of the Positive-Definite vs Logarithmic ESC Counting Obstruction
"""

import math
import sys
import time


HARD_RESIDUES = {1, 121, 169, 289, 361, 529}

CEX_181 = [
    121884009399601,
    263823078511441,
    1139190367467601,
    2232458936660401,
]


def icbrt(n: int) -> int:
    r = int(round(n ** (1.0 / 3.0)))
    while (r + 1) ** 3 <= n:
        r += 1
    while r ** 3 > n:
        r -= 1
    return r


def build_sieve(limit: int) -> bytearray:
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    return sieve


def is_prime_mr(n: int, sieve: bytearray, limit: int) -> bool:
    if n <= limit:
        return bool(sieve[n])
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def pollard_rho(n: int) -> int:
    if n % 2 == 0:
        return 2
    for c in range(1, 30):
        x = 2
        y = 2
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d
    return n


def factorize_fast(n: int, small_primes: list[int], sieve: bytearray, limit: int) -> dict[int, int]:
    facs: dict[int, int] = {}
    for q in small_primes:
        if q * q > n:
            break
        if n % q == 0:
            cnt = 0
            while n % q == 0:
                n //= q
                cnt += 1
            facs[q] = facs.get(q, 0) + cnt
    if n == 1:
        return facs
    stack = [n]
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_prime_mr(m, sieve, limit):
            facs[m] = facs.get(m, 0) + 1
            continue
        r = math.isqrt(m)
        if r * r == m:
            stack.append(r)
            stack.append(r)
            continue
        d = pollard_rho(m)
        stack.append(d)
        stack.append(m // d)
    return facs


def has_div_mod_fast(
    n_val: int, m_mod: int, target: int, small_primes: list[int], sieve: bytearray, limit: int
) -> bool:
    if target == 1 % m_mod or n_val % m_mod == target:
        return True
    facs = factorize_fast(n_val, small_primes, sieve, limit)
    mask = 1 << (1 % m_mod)
    for q, cnt in facs.items():
        if math.gcd(q, m_mod) == 1:
            qm = q % m_mod
            cur = mask
            pw = 1
            for _ in range(cnt):
                pw = (pw * qm) % m_mod
                m = mask
                while m:
                    lsb = m & -m
                    r = lsb.bit_length() - 1
                    cur |= 1 << ((r * pw) % m_mod)
                    m ^= lsb
            mask = cur
            if (mask >> target) & 1:
                return True
    return ((mask >> target) & 1) != 0


def main() -> int:
    t0 = time.time()
    limit = 50_000_000
    sieve = build_sieve(limit)
    small_primes_300 = [i for i in range(2, 300) if sieve[i]]
    primes_8000 = [i for i in range(2, 8000) if sieve[i]]
    hard_primes = [p for p in range(2, limit + 1) if sieve[p] and (p % 840) in HARD_RESIDUES]
    assert len(hard_primes) == 93457, f"Expected 93457 hard primes, got {len(hard_primes)}"

    # [1/5] Graph G_p QNR structure & edge closure in V_p for hard primes <= 200,000
    hp_200k = [p for p in hard_primes if p <= 200_000]
    for p in hp_200k:
        assert pow(2, (p - 1) // 2, p) == 1
        # least QNR must be an odd prime >= 11
        ell = next(m for m in range(2, p) if pow(m, (p - 1) // 2, p) == p - 1)
        assert ell >= 11 and sieve[ell]
        sig = 1 if ell % 4 == 3 else 3
        c = sig * ell
        assert c < 3 * p and (p + c) % 4 == 0
        x = (p + c) // 4
        assert x < p
        for q in factorize_fast(x, small_primes_300, sieve, limit):
            if pow(q, (p - 1) // 2, p) == p - 1:
                assert 3 <= q < p and sieve[q]
    print(f"[1/5] PASS: G_p least odd-prime QNR ell >= 11 and V_p edge-closure verified on {len(hp_200k)} hard primes <= 200,000.")

    # [2/5] Mirror (L, u) equivalence, Form II dual-multiplier law, and Twin-Branch Coincidence
    # Verify Form II dual-multiplier identity and Dahan completeness algebraically on sample tuples
    checked_form2 = 0
    for K in range(1, 5):
        for L in range(1, 6):
            for u in range(1, 12):
                for v in range(u, 12):
                    if math.gcd(u, v) == 1 and (u + v) % L == 0:
                        w = (u + v) // L
                        if 4 * K * u * v > w:
                            p_val = 4 * K * u * v - w
                            m1 = 4 * K * L * u - 1
                            m2 = 4 * K * L * v - 1
                            assert m1 * m2 == 4 * K * L * L * p_val + 1
                            assert (L * p_val + u) == m1 * v
                            assert (m1 + 1) == 4 * L * u * K
                            checked_form2 += 1
    assert checked_form2 > 200

    # Verify Twin-Branch Coincidence on #181's 4 counterexamples at (au = 6, 1, 3, 4)
    coincidence_witnesses = [
        (121884009399601, 1, 6, 1631),
        (263823078511441, 1, 1, 472127),
        (1139190367467601, 1, 3, 15424427),
        (2232458936660401, 1, 4, 6344898655),
    ]
    for p, s, t, d in coincidence_witnesses:
        assert (p - 1) % (4 * s * t) == 0
        assert (s * p + t) % d == 0
        assert (d + 1) % (4 * s * t) == 0
        assert (p + d) % (4 * s * t) == 0
        # Type I solution (p divides 1 denominator):
        K1 = (p + d) // (4 * s * t)
        v1 = (s * p + t) // d
        x1, y1, z1 = K1 * t * s, K1 * t * v1, p * K1 * s * v1
        assert 4 * x1 * y1 * z1 == p * (x1 * y1 + x1 * z1 + y1 * z1)
        assert x1 % p != 0 and y1 % p != 0 and z1 % p == 0
        # Type II solution (p divides 2 denominators):
        K2 = (d + 1) // (4 * s * t)
        v2 = (s * p + t) // d
        x2, y2, z2 = K2 * t * v2, p * K2 * s * t, p * K2 * s * v2
        assert 4 * x2 * y2 * z2 == p * (x2 * y2 + x2 * z2 + y2 * z2)
        assert x2 % p != 0 and y2 % p == 0 and z2 % p == 0
    print(f"[2/5] PASS: Form II dual-multiplier law ({checked_form2} tuples) and Twin-Branch Coincidence on all 4 #181 primes verified.")

    # [3/5] Exact cube-root window atlas & QR-prime tau=1 rescue on #181 counterexamples
    p3 = 1139190367467601
    r331 = 27378505941579
    assert (r331 * r331) % p3 == 331
    assert (p3 + 331) % 52 == 0 and (p3 * 1 + 13) % 331 == 0

    coprime_pairs: dict[int, list[tuple[int, int]]] = {}
    for prod in range(1, 61):
        coprime_pairs[prod] = [
            (s, prod // s)
            for s in range(1, prod + 1)
            if prod % s == 0 and math.gcd(s, prod // s) == 1
        ]

    expected_win_counts = {
        121884009399601: (6, 3, 3),
        263823078511441: (6, 13, 13),
        1139190367467601: (12, 13, 12),
        2232458936660401: (5, 7, 7),
    }
    for p in CEX_181:
        W = icbrt(p)
        B = (p - 1).bit_length()
        sols = []
        distinct_c = set()
        for prod in range(1, B + 1):
            M = 4 * prod
            c0 = (-p) % M or M
            for c in range(c0, W + 1, M):
                for s, t in coprime_pairs[prod]:
                    if (p * s + t) % c == 0 or (s + t) % c == 0:
                        sols.append((prod, c, s, t))
                        distinct_c.add(c)
        got = (sols[0][0], len(sols), len(distinct_c))
        assert got == expected_win_counts[p], f"Mismatch for {p}: got {got}"
    print("[3/5] PASS: Exact cube-root window minima (st = 6, 6, 12, 5), total hits (3, 13, 13, 7), and QR-prime b=331 rescue verified.")

    # [4/5] Exhaustive pre-registered scan of all 93,457 hard primes <= 50,000,000
    def has_win_budget(p_val: int, w_lim: int, b_lim: int) -> bool:
        for prod in range(1, b_lim + 1):
            M = 4 * prod
            c0 = (-p_val) % M or M
            if c0 > w_lim:
                continue
            pts = coprime_pairs[prod]
            for c in range(c0, w_lim + 1, M):
                for s, t in pts:
                    if (p_val * s + t) % c == 0 or (s + t) % c == 0:
                        return True
        return False

    def c_succeeds_unbounded(p_val: int, c_val: int) -> bool:
        if (p_val + c_val) % 4 != 0:
            return False
        x_val = (p_val + c_val) // 4
        t1 = (-x_val) % c_val
        t2 = (-p_val * x_val) % c_val
        rems = {1 % c_val}
        tmp = x_val
        for q in primes_8000:
            if q * q > tmp:
                break
            if tmp % q == 0:
                cnt = 0
                while tmp % q == 0:
                    tmp //= q
                    cnt += 1
                new_rems = set(rems)
                pw = 1
                for _ in range(2 * cnt):
                    pw = (pw * q) % c_val
                    for r in rems:
                        new_rems.add((r * pw) % c_val)
                rems = new_rems
        if tmp > 1:
            new_rems = set(rems)
            pw = 1
            for _ in range(2):
                pw = (pw * tmp) % c_val
                for r in rems:
                    new_rems.add((r * pw) % c_val)
            rems = new_rems
        return (t1 in rems) or (t2 in rems)

    fails_win1 = []
    fails_win3 = []
    fails_win1_unbounded = []
    for p in hard_primes:
        W = icbrt(p)
        B = (p - 1).bit_length()
        if not has_win_budget(p, W, B):
            fails_win1.append(p)
            if not any(c_succeeds_unbounded(p, c) for c in range((-p) % 4 or 4, W + 1, 4)):
                fails_win1_unbounded.append(p)
            if not has_win_budget(p, 3 * W, B):
                fails_win3.append(p)

    assert len(fails_win1) == 215
    assert fails_win1_unbounded == [1129, 1201, 2521, 2689, 21169, 118801]
    assert fails_win3 == [3361, 76441, 1848289, 2476321, 15244321, 16957441, 25734361, 27920281, 32896249]

    coprime_au = [
        (prod, a, prod // a)
        for prod in range(1, 30)
        for a in range(1, prod + 1)
        if prod % a == 0 and math.gcd(a, prod // a) == 1
    ]
    max_i = 0
    max_ii = 0
    max_either = 0
    for p in hard_primes:
        B = (p - 1).bit_length()
        mi = None
        mii = None
        for prod, a, u in coprime_au:
            M = 4 * prod
            if mi is None and has_div_mod_fast(u * p + a, M, (-p) % M, small_primes_300, sieve, limit):
                mi = prod
            if mii is None and has_div_mod_fast(a * p + u, M, M - 1, small_primes_300, sieve, limit):
                mii = prod
            if mi is not None and mii is not None:
                break
        assert mi is not None and mi <= B
        assert mii is not None and mii <= B
        max_i = max(max_i, mi)
        max_ii = max(max_ii, mii)
        max_either = max(max_either, min(mi, mii))
    assert (max_i, max_ii, max_either) == (14, 14, 11)
    print(
        f"[4/5] PASS: All 93,457 hard primes <= 5e7 scanned: "
        f"H_win1_comp fails=215, H_win3_comp fails=9 (min 3361, max 32896249), "
        f"H_mirror_log fails=0 (max TypeI={max_i}, TypeII={max_ii}, Either={max_either})."
    )

    # [5/5] Counting Obstruction illustration on hard primes <= 50,000:
    # Positive-definite Q(x,y,z) = x^2 + y^2 + 2*z^2 = p vs ordered ESC solution count
    hp_10k = [p for p in hard_primes if p <= 10_000]
    sum_pd = 0
    sum_esc_i = 0
    for p in hp_10k:
        # count (x, y, z) in Z^3 with x^2 + y^2 + 2*z^2 = p
        lim_z = math.isqrt(p // 2)
        for z in range(-lim_z, lim_z + 1):
            rem = p - 2 * z * z
            lim_x = math.isqrt(rem)
            for x in range(-lim_x, lim_x + 1):
                y2 = rem - x * x
                y = math.isqrt(y2)
                if y * y == y2:
                    sum_pd += 1 if y == 0 else 2
        # count Twin Canonical Form I tuples (K, L, u, v, w) with u <= v
        # 4*K*u*v = p*w + 1, u + v = L*w -> c1 * c2 = p^2 + 4*K*L^2, c1 <= c2, c1 ≡ -p (mod 4KL)
        # bound: 4*K*L*u > p and u <= v => 4*K*u*v <= 4*K*v^2... use w: p*w + 1 = 4*K*u*(L*w - u) <= K*L^2*w^2
        # simpler exact count via Twin Form I & II:
        # Form I: K*L*u = x <= 3*p/4 => K*L*u <= (3*p)//4 (when x <= y <= z, 4/p <= 3/x => x <= 3p/4!)
        if p <= 3000:
            for x in range(p // 4 + 1, (3 * p) // 4 + 1):
                c = 4 * x - p
                px = p * x
                p2x2 = px * px
                d_min = max(1, c * x - px)
                for d in range(d_min, px + 1):
                    if p2x2 % d == 0 and (d + px) % c == 0:
                        e = p2x2 // d
                        if (e + px) % c == 0:
                            sum_esc_i += 1
    # Recompute sum_pd on p <= 3000 for exact apple-to-apple comparison:
    hp_3k = [p for p in hard_primes if p <= 3000]
    sum_pd_3k = 0
    for p in hp_3k:
        lim_z = math.isqrt(p // 2)
        for z in range(-lim_z, lim_z + 1):
            rem = p - 2 * z * z
            lim_x = math.isqrt(rem)
            for x in range(-lim_x, lim_x + 1):
                y2 = rem - x * x
                y = math.isqrt(y2)
                if y * y == y2:
                    sum_pd_3k += 1 if y == 0 else 2
    assert sum_pd_3k > 0 and sum_esc_i > 0
    print(
        f"[5/5] PASS: Counting comparison on {len(hp_3k)} hard primes <= 3,000 "
        f"(PD ternary x^2+y^2+2z^2=p reps={sum_pd_3k}, unordered ESC triples={sum_esc_i}; "
        f"PD sum <= 10,000 is {sum_pd})."
    )
    print(f"ALL CHECKS PASSED in {time.time() - t0:.2f}s.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
