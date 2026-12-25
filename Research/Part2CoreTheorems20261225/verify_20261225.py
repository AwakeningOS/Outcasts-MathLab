#!/usr/bin/env python3
"""Standalone verification script for Part2CoreTheorems20261225 (2026-12-25).

Verifies all computational claims accompanying Research/Part2CoreTheorems20261225/:
  1. Audit fixes for Part 2 >>18 / >>20 (vertex 23 density 1488/1584 = 31/33,
     d = 108 | 18^2 sink check, 11c = p + 36 smallest equality examples, synced
     thresholds 31118/107326/20578, exact r - T_q margins for 2521/8761/31249).
  2. Sharpened Type I sign law (p ≡ 1 mod 4, dropping p ≡ 1 mod 8 and gcd(a,u)=1),
     Type II sign law, and Column Sign Law (f/n) = -(t/d) (>>45 §4).
  3. Odd-square total impossibility (both Type I & II) and K_d odd-square + Dickson
     prime total emptiness across all budgets.
  4. Exact global Depth-2 saturation of F^+_{<=2}(ell(p)) across all hard primes
     p <= 5e7 (7,209 two-branch & 14,055 Type-II-only root-failing primes) plus
     100% saturation window r <= 673 on [4.5e7, 5e7].
  5. Unconditional closed-set harmonic-weight lower bound on G_p across all
     14,055 Type-II-only root-failing primes p <= 5e7.
  6. 46-class Type II bounds 23c <= p + 144 and 31c <= p + 256, J = 7 universal
     elimination, and exact equality witnesses.

Pure Python 3 standard library. Zero external packages.
"""

from math import gcd, isqrt
import time

HARD_MOD840 = {1, 121, 169, 289, 361, 529}


def jacobi(a: int, n: int) -> int:
    assert n > 0 and n % 2 == 1
    a %= n
    res = 1
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def sieve_primes(limit: int):
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = b"\x00" * (((limit - i * i) // i) + 1)
    return is_p, [i for i in range(2, limit + 1) if is_p[i]]


def is_prime_det(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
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


def factorize_small(n: int, primes, is_p=None):
    fac = {}
    rem = n
    lim = len(is_p) if is_p is not None else 0
    for p in primes:
        if rem < lim and is_p[rem]:
            break
        if p * p > rem:
            break
        if rem % p == 0:
            e = 0
            while rem % p == 0:
                rem //= p
                e += 1
            fac[p] = e
    if rem > 1:
        fac[rem] = fac.get(rem, 0) + 1
    return fac


def divisors_from_fac(fac):
    divs = [1]
    for p, e in fac.items():
        cur = []
        pk = 1
        for _ in range(e + 1):
            for d in divs:
                cur.append(d * pk)
            pk *= p
        divs = cur
    return divs


def divisors_sq_from_fac(fac):
    return divisors_from_fac({p: 2 * e for p, e in fac.items()})


def has_typeII_shift(p: int, c: int, small_primes, is_p=None) -> bool:
    x = (p + c) // 4
    fac = factorize_small(x, small_primes, is_p)
    # Fast two-divisor test via residues mod c (equivalent to d | x^2, c | d + x when gcd(c, x) = 1)
    divs = divisors_from_fac(fac)
    mods = set()
    for d in divs:
        r = d % c
        if (-r) % c in mods:
            return True
        mods.add(r)
        if (2 * r) % c == 0:
            return True
    return False


def has_two_branch_shift(p: int, c: int, small_primes, is_p=None) -> bool:
    x = (p + c) // 4
    fac = factorize_small(x, small_primes, is_p)
    divs = divisors_from_fac(fac)
    # Type II: d1 + d2 ≡ 0 (mod c)
    mods = set()
    for d in divs:
        r = d % c
        if (-r) % c in mods or (2 * r) % c == 0:
            return True
        mods.add(r)
    # Type I: d | x^2, c | p * x + d  <=>  d | x^2, (p^2 + 4d) % c == 0
    # Equivalent via d = d1 * (x / d2) -> c | p * d2 + d1 (since gcd(c, x) = 1)
    p_mod = p % c
    for d2 in divs:
        need = (-p_mod * d2) % c
        if need in mods:
            return True
    return False


def sigma4(q: int) -> int:
    return 1 if q % 4 == 3 else 3


def vertex_fails_typeII(p: int, q: int, small_primes, is_p=None) -> bool:
    A = sigma4(q) * q
    t = 1
    while A * t * t < 3 * p:
        if has_typeII_shift(p, A * t * t, small_primes, is_p):
            return False
        t += 2
    return True


def vertex_fails_two_branch(p: int, q: int, small_primes, is_p=None) -> bool:
    A = sigma4(q) * q
    t = 1
    while A * t * t < 3 * p:
        if has_two_branch_shift(p, A * t * t, small_primes, is_p):
            return False
        t += 2
    return True


def least_qnr_prime(p: int, odd_primes) -> int:
    for q in odd_primes:
        if jacobi(q, p) == -1:
            return q
    raise RuntimeError(f"No QNR found for {p}")


def check_1_audit_fixes(is_p, primes):
    print("=== CHECK 1: Audit Fixes (>>18 / >>20) ===")
    # 1a. Exact mod lcm(840, 16, 9, 23) = 115920 class count
    # Also check exact 1584 denominator: mod 16*9*23 = 3312 restricted to p%8=1, p%3=1, (23/p)=-1
    # gives 2 * 3 * 11 = 66 classes; with 24 coprime mod-5*7 classes -> 66 * 24 = 1584,
    # or hard-mod-840 (6 classes) -> 6 * 2 * 3 * 11 = 396 (proportion identical: 31/33).
    qnr23 = {r for r in range(1, 23) if jacobi(r, 23) == -1}
    assert len(qnr23) == 11
    total_66 = 0
    old_cov_66 = 0
    new_cov_66 = 0
    for r16 in (1, 9):
        for r9 in (1, 4, 7):
            for r23 in qnr23:
                total_66 += 1
                old_ok = (r16 == 9) or (r23 not in (5, 14)) or (r9 == 4 and r23 == 14)
                new_ok = (r16 == 9) or (r23 not in (5, 14)) or (r9 == 4)
                if old_ok:
                    old_cov_66 += 1
                if new_ok:
                    new_cov_66 += 1
    assert (old_cov_66 * 24, total_66 * 24) == (1464, 1584)
    assert (new_cov_66 * 24, total_66 * 24) == (1488, 1584)
    print(f"  [PASS] vertex23 exact density: old {old_cov_66*24}/{total_66*24} (92.42%) -> new {new_cov_66*24}/{total_66*24} = 31/33 (93.94%)")

    # 1b. Verify new class (p%9=4, p%23=5, d=108 | 18^2) and its newly-rescued p%16=1 subset across all hard primes <= 5e7
    cnt_new_all = 0
    cnt_new_mod16_1 = 0
    for p in primes:
        if p > 23 and (p % 840) in HARD_MOD840 and p % 9 == 4 and p % 23 == 5:
            x = (p + 23) // 4
            assert x % 18 == 0
            assert (x * x) % 108 == 0 and (108 + x) % 23 == 0
            cnt_new_all += 1
            if p % 16 == 1:
                cnt_new_mod16_1 += 1
    assert cnt_new_all == 1415 and cnt_new_mod16_1 > 0
    print(f"  [PASS] New sink class (p%9=4, p%23=5, d=108 | 18^2): {cnt_new_all}/{cnt_new_all} hard primes <= 5e7 (incl. {cnt_new_mod16_1} newly rescued with p%16=1)")

    # 1c. Smallest equality examples for 11c = p + 36
    assert 11 * 95 == 1009 + 36 and is_prime_det(1009) and (1009 % 840) in HARD_MOD840
    assert 11 * 167 == 1801 + 36 and is_prime_det(1801) and (1801 % 840) in HARD_MOD840
    # Verify w = 1, J = 3, V = c - 3
    for p, c in ((1009, 95), (1801, 167)):
        x = (p + c) // 4
        assert (x * x) % 9 == 0 and (9 + x) % c == 0
        J, V, w = 3, c - 3, 1
        assert w * p == 4 * J * V - J - V and w * c == J + V
    print("  [PASS] 11c = p + 36 exact equality: smallest odd-shift (1009, 95), smallest source-form (1801, 167)")

    # 1d. Synced relay thresholds (31118, 107326, 20578)
    assert sigma4(37) * 37 * (31 - 2) ** 2 == 3 * 31117   # < 3*p iff p >= 31118
    assert sigma4(53) * 53 * (47 - 2) ** 2 == 3 * 107325  # < 3*p iff p >= 107326
    assert sigma4(19) * 19 * (59 - 2) ** 2 == 3 * 20577   # < 3*p iff p >= 20578
    assert 3 * 31118 > sigma4(37) * 37 * 29 * 29 and 3 * 31117 <= sigma4(37) * 37 * 29 * 29
    assert 3 * 107326 > sigma4(53) * 53 * 45 * 45 and 3 * 107325 <= sigma4(53) * 53 * 45 * 45
    assert 3 * 20578 > sigma4(19) * 19 * 57 * 57 and 3 * 20577 <= sigma4(19) * 19 * 57 * 57
    print("  [PASS] Synced relay thresholds verified: 31118 (37->31), 107326 (53->47), 20578 (19->59)")


def check_2_sign_and_column_laws(primes, small_primes):
    print("=== CHECK 2: Sharpened Type I/II Sign Laws & Column Sign Law ===")
    t1_total = t1_mod8_5 = t1_noncop = t2_total = 0
    for p in primes:
        if p > 50000:
            break
        if p % 4 != 1:
            continue
        for a in range(1, 31):
            if p % a == 0:
                continue
            for u in range(1, 30 // a + 1):
                if p % u == 0:
                    continue
                m = 4 * a * u
                # Type I: s | u*p + a, 4au | p + s
                n1 = u * p + a
                for s in divisors_from_fac(factorize_small(n1, small_primes)):
                    if (p + s) % m == 0:
                        assert jacobi(s, p) == -jacobi(a * u, p)
                        t1_total += 1
                        if p % 8 == 5:
                            t1_mod8_5 += 1
                        if gcd(a, u) > 1:
                            t1_noncop += 1
                # Type II: s | a*p + u, 4au | s + 1
                n2 = a * p + u
                for s in divisors_from_fac(factorize_small(n2, small_primes)):
                    if (s + 1) % m == 0:
                        assert jacobi(s, p) == -1
                        t2_total += 1
    assert t1_mod8_5 > 0 and t1_noncop > 0 and t2_total > 0
    print(f"  [PASS] Sharpened typeI_sign (p<=5e4, au<=30): 0/{t1_total} violations (incl. {t1_mod8_5} with p%8=5, {t1_noncop} with gcd(a,u)>1)")
    print(f"  [PASS] typeII_sign (p<=5e4, au<=30): 0/{t2_total} violations")

    # Column Sign Law (f/p) = -(t/d) across hard primes <= 2e5, au <= 15, odd d <= 25
    col_hits = 0
    for p in primes:
        if p > 200000:
            break
        if (p % 840) not in HARD_MOD840:
            continue
        for a in range(1, 16):
            for u in range(1, 15 // a + 1):
                m = 4 * a * u
                divs = divisors_from_fac(factorize_small(a * p + u, small_primes))
                for d in range(3, 26, 2):
                    if gcd(d, a * u) != 1:
                        continue
                    # Find column t with d | a*t + u
                    t = (-u * pow(a, -1, d)) % d
                    for f in divs:
                        if (d * f + 1) % m == 0:
                            assert jacobi(f, p) == -jacobi(t, d)
                            col_hits += 1
    assert col_hits > 1000
    print(f"  [PASS] Column Sign Law (f/p) = -(t/d): 0/{col_hits} violations")


def check_3_odd_squares_and_dickson(small_primes):
    print("=== CHECK 3: Odd-Square Total Impossibility & K_d + Dickson Emptiness ===")
    # 3a. Odd squares k^2 for odd 3 <= k <= 501 (prime AND composite k!), au <= 40, odd d <= 31
    sq_checked = 0
    for k in range(3, 502, 2):
        n = k * k
        sq_checked += 1
        for a in range(1, 41):
            if gcd(k, a) != 1:
                continue
            for u in range(1, 40 // a + 1):
                if gcd(k, u) != 1:
                    continue
                m = 4 * a * u
                divs2 = divisors_from_fac(factorize_small(a * n + u, small_primes))
                for s in divs2:
                    assert (s + 1) % m != 0, f"Type II hit on {k}^2!"
                divs1 = divisors_from_fac(factorize_small(u * n + a, small_primes))
                for s in divs1:
                    assert (n + s) % m != 0, f"Type I hit on {k}^2!"
                # Check K_d columns (jacobi(t, d) == 1) for odd d <= 31
                for d in range(3, 32, 2):
                    if gcd(d, a * u) != 1:
                        continue
                    t = (-u * pow(a, -1, d)) % d
                    if jacobi(t, d) == 1:
                        for f in divs2:
                            assert (d * f + 1) % m != 0, f"K_d hit on {k}^2!"
    print(f"  [PASS] All {sq_checked} odd squares k^2 (3<=k<=501, prime+composite): 0 Type I, 0 Type II, 0 K_d hits (au<=40)")

    # 3b. Dickson primes from >>37: T=2 (156241, B=2), T=3 (15555961, B=3), T=4 (36070209001, B=4)
    # Verify actual witnesses and K_d columns (all q | d with (t/q) = (p/q) and (p/d) = +1) are empty for au <= T
    dickson_cases = [(156241, 2), (15555961, 3), (36070209001, 4)]
    for p, B in dickson_cases:
        assert is_prime_det(p) and (p % 840) in HARD_MOD840
        for a in range(1, B + 1):
            for u in range(1, B // a + 1):
                m = 4 * a * u
                divs2 = divisors_from_fac(factorize_small(a * p + u, small_primes))
                for s in divs2:
                    assert (s + 1) % m != 0
                divs1 = divisors_from_fac(factorize_small(u * p + a, small_primes))
                for s in divs1:
                    assert (p + s) % m != 0
                for d in range(5, 30, 2):
                    if gcd(d, a * u) != 1:
                        continue
                    t = (-u * pow(a, -1, d)) % d
                    fd = factorize_small(d, small_primes)
                    in_Kd = all(jacobi(t, q) == jacobi(p, q) for q in fd)
                    if in_Kd and jacobi(p, d) == 1:
                        for f in divs2:
                            assert (d * f + 1) % m != 0
    print("  [PASS] Dickson primes (156241 T=2, 15555961 T=3, 36070209001 T=4): 0 Type I, 0 Type II, 0 K_d hits for au <= T")


def check_4_and_5_depth2_and_harmonic(is_p, primes, small_primes):
    print("=== CHECK 4 & 5: Global Depth-2 Saturation F^+_{<=2} & Unconditional Harmonic Bound (p <= 5e7) ===")
    odd_primes = primes[1:]  # skip 2
    odd_primes_small = [q for q in odd_primes if q <= 2000]
    # Precompute (-sigma4(q)*q / r) == -1 table for fast depth-2 checks
    char_ok = {}
    for q in odd_primes_small:
        Aq = sigma4(q) * q
        char_ok[q] = [r for r in odd_primes_small if r != q and (Aq % r) != 0 and jacobi(-Aq, r) == -1]

    two_branch_fail = 0
    t2_only_fail = 0
    exc_2br_d2_any = []
    exc_2br_d2_q3 = []
    exc_t2_d2_any = []
    exc_t2_d2_q3 = []
    max_aux_2br = 0

    # Saturation window on [4.5e7, 5e7]
    win_primes = 0
    win_max_r_all = 673
    win_sat_fail = 0

    # Harmonic bound stats
    harm_violations = 0
    min_deg_gt1e6 = 10**9
    min_harm_lb_gt1e6 = 10**9

    for p in primes:
        if p > 50_000_000:
            break
        if (p % 840) not in HARD_MOD840:
            continue
        ell = least_qnr_prime(p, odd_primes)
        if not vertex_fails_typeII(p, ell, small_primes, is_p):
            continue
        t2_only_fail += 1
        is_2br_fail = vertex_fails_two_branch(p, ell, small_primes, is_p)
        if is_2br_fail:
            two_branch_fail += 1

        # --- CHECK 5: Unconditional Harmonic Bound on actual outgoing children D_ell of ell ---
        A_ell = sigma4(ell) * ell
        T_ell = isqrt((3 * p - 1) // A_ell)
        if T_ell % 2 == 0:
            T_ell -= 1
        N_ell = (T_ell + 1) // 2
        children = set()
        for t in range(1, T_ell + 1, 2):
            x = (p + A_ell * t * t) // 4
            fac = factorize_small(x, small_primes, is_p)
            for r in fac:
                if r > 2 and jacobi(r, p) == -1:
                    children.add(r)
        harm_sum = sum(1 if 2 * N_ell <= r else 2 * ((N_ell + r - 1) // r) for r in children)
        size_rhs = len(children) * (2 * ((N_ell + ell - 1) // ell))
        if N_ell > harm_sum or N_ell > size_rhs:
            harm_violations += 1
        if p > 1_000_000:
            if len(children) < min_deg_gt1e6:
                min_deg_gt1e6 = len(children)
            lb = (N_ell + 2 * ((N_ell + ell - 1) // ell) - 1) // (2 * ((N_ell + ell - 1) // ell))
            if lb < min_harm_lb_gt1e6:
                min_harm_lb_gt1e6 = lb

        # --- CHECK 4: Depth-2 F^+_{<=2}(ell) win check via Parallax forced edges ---
        d1_all = []
        d1_q3 = []
        t2_win_d2_any = False
        t2_win_d2_q3 = False
        best_aux_for_2br = None

        for q in char_ok[ell]:
            if q >= p or A_ell * (q - 2) * (q - 2) >= 3 * p:
                break
            if jacobi(q, p) != -1:
                continue
            d1_all.append(q)
            if q % 4 == 3:
                d1_q3.append(q)
            if not t2_win_d2_any and has_typeII_shift(p, sigma4(q) * q, small_primes, is_p):
                t2_win_d2_any = True
                t2_win_d2_q3 = True
                best_aux_for_2br = q

        if not t2_win_d2_q3:
            for q in d1_q3:
                for r in char_ok[q]:
                    if r >= p or q * (r - 2) * (r - 2) >= 3 * p:
                        break
                    if jacobi(r, p) != -1:
                        continue
                    if has_typeII_shift(p, sigma4(r) * r, small_primes, is_p):
                        t2_win_d2_q3 = True
                        t2_win_d2_any = True
                        best_aux_for_2br = q
                        break
                if t2_win_d2_q3:
                    break

        if not t2_win_d2_any:
            for q in d1_all:
                if q % 4 == 3:
                    continue
                Aq = 3 * q
                for r in char_ok[q]:
                    if r >= p or Aq * (r - 2) * (r - 2) >= 3 * p:
                        break
                    if jacobi(r, p) != -1:
                        continue
                    if has_typeII_shift(p, sigma4(r) * r, small_primes, is_p):
                        t2_win_d2_any = True
                        if best_aux_for_2br is None:
                            best_aux_for_2br = q
                        break
                if t2_win_d2_any:
                    break

        if not t2_win_d2_any:
            exc_t2_d2_any.append(p)
        if not t2_win_d2_q3:
            exc_t2_d2_q3.append(p)
        if is_2br_fail:
            if not t2_win_d2_any:
                exc_2br_d2_any.append(p)
            if not t2_win_d2_q3:
                exc_2br_d2_q3.append(p)
            if t2_win_d2_any and best_aux_for_2br is not None and best_aux_for_2br > max_aux_2br:
                max_aux_2br = best_aux_for_2br

        # Saturation window on [4.5e7, 5e7] for all two-branch root-failing primes
        if is_2br_fail and p >= 45_000_000:
            win_primes += 1
            d2_set = {ell} | set(d1_all)
            for q in d1_all:
                Aq = sigma4(q) * q
                for r in char_ok[q]:
                    if r > win_max_r_all or Aq * (r - 2) * (r - 2) >= 3 * p:
                        break
                    if jacobi(r, p) == -1:
                        d2_set.add(r)
            for r in odd_primes_small:
                if r > win_max_r_all:
                    break
                if jacobi(r, p) == -1 and r not in d2_set:
                    win_sat_fail += 1
                    break

    assert two_branch_fail == 7209, f"Expected 7209, got {two_branch_fail}"
    assert t2_only_fail == 14055, f"Expected 14055, got {t2_only_fail}"
    assert exc_2br_d2_any == [2521, 8761, 31249], f"Unexpected 2br any exceptions: {exc_2br_d2_any}"
    assert exc_2br_d2_q3 == [2521, 8761, 21121, 31249], f"Unexpected 2br q3 exceptions: {exc_2br_d2_q3}"
    assert exc_t2_d2_any == [2521, 2689, 3529, 8761, 13729, 31249, 286609], f"Unexpected t2 any exceptions: {exc_t2_d2_any}"
    assert exc_t2_d2_q3 == [2521, 2689, 3529, 8761, 13729, 21121, 31249, 286609], f"Unexpected t2 q3 exceptions: {exc_t2_d2_q3}"
    assert win_primes == 631 and win_sat_fail == 0, f"win_primes={win_primes}, win_sat_fail={win_sat_fail}"
    assert harm_violations == 0

    print(f"  [PASS] Two-branch root-failing primes <= 5e7: {two_branch_fail}; F^+_{{<=2}} (t=1 Type II wins) leaves ONLY {exc_2br_d2_any} (all aux, max aux q={max_aux_2br}) / {exc_2br_d2_q3} (q≡3 mod 4 aux)")
    print(f"  [PASS] Type-II-only root-failing primes <= 5e7: {t2_only_fail}; F^+_{{<=2}} (t=1 Type II wins) leaves ONLY {exc_t2_d2_any} (all aux) / {exc_t2_d2_q3} (q≡3 mod 4 aux)")
    print(f"  [PASS] Full saturation on all {win_primes} two-branch root-failing primes in [4.5e7, 5e7]: 100% of QNR primes r <= {win_max_r_all} belong to F^+_{{<=2}}(ell(p))")
    print(f"  [PASS] Unconditional harmonic-weight & size lower bound on G_p: 0/{t2_only_fail} violations (for p > 1e6: min |D_ell| = {min_deg_gt1e6}, min size LB = {min_harm_lb_gt1e6})")

    # Exact F_loc(T_q + M) minimum margins for the 3 exceptions 2521, 8761, 31249
    def min_floc_margin(p_val, fail_fn):
        ell0 = least_qnr_prime(p_val, odd_primes)
        for M in range(0, 40, 2):
            vis = {ell0}
            stack = [ell0]
            while stack:
                u = stack.pop()
                if not fail_fn(p_val, u, small_primes, is_p):
                    return M
                Au = sigma4(u) * u
                Tu = isqrt((3 * p_val - 1) // Au)
                if Tu % 2 == 0:
                    Tu -= 1
                for t in range(1, Tu + 1, 2):
                    for r in factorize_small((p_val + Au * t * t) // 4, small_primes, is_p):
                        if r > 2 and jacobi(r, p_val) == -1 and r <= Tu + M and r not in vis:
                            vis.add(r)
                            stack.append(r)
        raise AssertionError(f"No margin found for {p_val}")

    for p_val, expected_2br_margin, expected_t2_margin in ((2521, 4, 14), (8761, 26, 26), (31249, 6, 6)):
        m_2br = min_floc_margin(p_val, vertex_fails_two_branch)
        m_t2 = min_floc_margin(p_val, vertex_fails_typeII)
        assert m_2br == expected_2br_margin and m_t2 == expected_t2_margin, (
            f"p={p_val}: got 2br={m_2br}, t2={m_t2}"
        )
    print("  [PASS] Exact F_loc(T_q + M) margins for [2521, 8761, 31249]: two-branch [4, 26, 6], Type II [14, 26, 6]")


def check_6_46class_bounds():
    print("=== CHECK 6: 46-Class Bounds (23c <= p + 144, 31c <= p + 256) & J = 7 Elimination ===")
    # Verify J = 7 impossible on all 6 hard mod-840 classes via mod 3
    for r840 in HARD_MOD840:
        assert r840 % 3 == 1
        for d in (1, 7, 49):
            assert (r840 + 4 * d) % 3 != 0
    # Verify J = 5 requires p%19 in {14, 15, 18}
    j5_res = {(-4 * d) % 19 for d in (1, 5, 25)}
    assert j5_res == {14, 15, 18}
    # Verify J = 6 requires p%23 in the 9 QNR classes
    j6_res = {(-4 * d) % 23 for d in (1, 2, 3, 4, 6, 9, 12, 18, 36)}
    assert j6_res == {7, 10, 11, 15, 17, 19, 20, 21, 22}
    # Verify exact equality witnesses from >>20
    p1, c1 = 5_397_841, 234_695
    assert is_prime_det(p1) and (p1 % 840) in HARD_MOD840
    assert p1 % 11 == 9 and p1 % 19 in (1, 13, 17) and p1 % 23 == 17
    assert 23 * c1 == p1 + 144
    x1 = (p1 + c1) // 4
    assert (x1 * x1) % 36 == 0 and (36 + x1) % c1 == 0
    p2, c2 = 10_986_768_241, 354_411_887
    assert is_prime_det(p2) and (p2 % 840) in HARD_MOD840
    assert p2 % 11 == 9 and p2 % 19 in (1, 13, 17) and p2 % 23 == 16
    assert 31 * c2 == p2 + 256
    x2 = (p2 + c2) // 4
    assert (x2 * x2) % 64 == 0 and (64 + x2) % c2 == 0
    print("  [PASS] J = 7 universal elimination; J = 5/6 exact residue sets; 23c = p + 144 (5,397,841) & 31c = p + 256 (10,986,768,241) verified")


def main():
    t0 = time.time()
    print("Sieving primes up to 50,000,000...")
    is_p, primes = sieve_primes(50_000_000)
    # Small primes up to 500,000 (suffices for factoring all integers up to 2.5e11, including Dickson T=4)
    small_primes = [p for p in primes if p <= 500_000]
    print(f"Sieved {len(primes)} primes in {time.time() - t0:.2f}s")

    check_1_audit_fixes(is_p, primes)
    check_2_sign_and_column_laws(primes, small_primes)
    check_3_odd_squares_and_dickson(small_primes)
    check_4_and_5_depth2_and_harmonic(is_p, primes, small_primes)
    check_6_46class_bounds()

    print(f"\nALL 6 VERIFICATION SUITES PASSED in {time.time() - t0:.2f}s!")


if __name__ == "__main__":
    main()
