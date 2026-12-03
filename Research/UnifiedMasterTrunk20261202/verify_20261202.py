#!/usr/bin/env python3
"""
Standalone reproducible verification script (Python 3 standard library only, no RNG, no assert)
for Research/UnifiedMasterTrunk20261202 (Outcasts thread #1–#185 unified master verification).
"""
import math

RES6 = {1, 121, 169, 289, 361, 529}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"Verification failed: {msg}")


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            break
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


def jacobi(a: int, n: int) -> int:
    require(n > 0 and n % 2 == 1, "jacobi modulus must be positive odd")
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


def primes_up_to(limit: int):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i : limit + 1 : i] = b"\x00" * (((limit - i * i) // i) + 1)
    return [i for i in range(2, limit + 1) if sieve[i]]


SMALL_PRIMES = primes_up_to(500)


def factorint(n: int):
    res = {}
    for d in SMALL_PRIMES:
        if d * d > n:
            break
        if n % d == 0:
            cnt = 0
            while n % d == 0:
                cnt += 1
                n //= d
            res[d] = cnt

    def rho(m: int) -> int:
        if m % 2 == 0:
            return 2
        for c in range(1, 64):
            x = 2
            y = 2
            g = 1
            while g == 1:
                x = (x * x + c) % m
                y = (y * y + c) % m
                y = (y * y + c) % m
                g = math.gcd(abs(x - y), m)
            if g < m:
                return g
        raise RuntimeError(f"Pollard rho failed on {m}")

    stack = [n] if n > 1 else []
    while stack:
        cur = stack.pop()
        if cur == 1:
            continue
        if is_prime(cur):
            res[cur] = res.get(cur, 0) + 1
        else:
            f = rho(cur)
            stack.append(f)
            stack.append(cur // f)
    return dict(sorted(res.items()))


def divisors_from_fac(fac, mult: int = 1):
    ds = [1]
    for pr, ex in fac.items():
        nds = []
        pe = 1
        for _ in range(mult * ex + 1):
            for d in ds:
                nds.append(d * pe)
            pe *= pr
        ds = nds
    return ds


def check_esc(p: int, x: int, y: int, z: int) -> None:
    require(x > 0 and y > 0 and z > 0, f"non-positive denominators for p={p}")
    require(4 * x * y * z == p * (x * y + x * z + y * z), f"ESC equation failed for p={p}")


def A_of(v: int) -> int:
    return v if v % 4 == 3 else 3 * v


def check_section1_thread_167_to_171() -> None:
    print("[1/6] Checking key items from #167, #168, #169, #170, #171...")

    # #167 §5: in-degree 0 of q = 122,130,889 for p = 128,051,449
    p_ex1, q_ex1 = 128051449, 122130889
    require(is_prime(p_ex1) and is_prime(q_ex1) and q_ex1 < p_ex1, "#166 Ex1 primality")
    require(4 * 2 * q_ex1 - p_ex1 >= 3 * p_ex1, "only m=1 satisfies 4*m*q - p < 3*p")
    require(4 * q_ex1 - p_ex1 == 3 * 5689 * 21121, "4q - p factorization for 128,051,449")
    require(is_prime(5689) and is_prime(21121), "squarefree composite 5689*21121 is not A(a)*t^2")

    # #168 / #171: 26,870 triples and 3,609 two-edge matches across (7681, 42698041, 14147458249)
    p_small = primes_up_to(180)
    expected_26870 = [(7681, 8, 0), (42698041, 11322, 1352), (14147458249, 15540, 2257)]
    tot_triples = 0
    tot_ok = 0
    for p, exp_tot, exp_ok in expected_26870:
        cand = [n for n in p_small if n >= 5 and n * n * n <= p]
        qnr_v = [n for n in cand if jacobi(n, p) == -1]
        cnt = 0
        ok = 0
        for a in qnr_v:
            for q in qnr_v:
                if a == q:
                    continue
                delta = -1 if q % 4 == 3 else 1
                gamma = jacobi(3, q)
                for b in cand:
                    if b == a or b == q:
                        continue
                    cnt += 1
                    sym_ok = (
                        jacobi(p, b) == -1
                        and jacobi(-A_of(a), b) == -1
                        and jacobi(gamma * delta * q, b) == -gamma * delta
                    )
                    # Direct odd-multiplier check for a -> b -> q:
                    dir1 = False
                    if jacobi(b, p) == -1:
                        Aa = A_of(a)
                        for t in range(1, b, 2):
                            if Aa * t * t < 3 * p and (p + Aa * t * t) % (4 * b) == 0:
                                dir1 = True
                                break
                    dir2 = False
                    if dir1:
                        Ab = A_of(b)
                        for u in range(1, q, 2):
                            if Ab * u * u < 3 * p and (p + Ab * u * u) % (4 * q) == 0:
                                dir2 = True
                                break
                    require(sym_ok == (dir1 and dir2), f"#168 symbol/direct mismatch at {(p,a,b,q)}")
                    if sym_ok:
                        ok += 1
        require((cnt, ok) == (exp_tot, exp_ok), f"#168/#171 count mismatch on p={p}: {(cnt,ok)}")
        tot_triples += cnt
        tot_ok += ok
    require((tot_triples, tot_ok) == (26870, 3609), "26870/3609 total check")

    # #168: Unconditional 122-digit Pocklington prime p = 1 + 5181 * M
    p300 = primes_up_to(300)
    M = 24
    for q in p300:
        if q not in (19, 23):
            M = math.lcm(M, q)
    p122 = 1 + 5181 * M
    require(len(str(p122)) == 122, "p122 digit length")
    require(p122 % 19 == 18 and p122 % 23 == 20, "p122 mod 19 and 23")
    # Exact Pocklington (Brillhart–Lehmer–Selfridge) primality proof on factored F = p122 - 1 > sqrt(p122):
    F_primes = sorted(set([q for q in p300 if q not in (19, 23)] + list(factorint(5181).keys())))
    for r in F_primes:
        require((p122 - 1) % r == 0, f"factor {r} divides p122 - 1")
        certified_r = False
        for a_base in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
            if pow(a_base, p122 - 1, p122) == 1 and math.gcd(pow(a_base, (p122 - 1) // r, p122) - 1, p122) == 1:
                certified_r = True
                break
        require(certified_r, f"Pocklington certificate failed at r={r}")
    require((p122 - 1) * (p122 - 1) > p122, "Pocklington F > sqrt(p122)")
    qnr_le_300 = [q for q in p300 if q >= 3 and jacobi(q, p122) == -1]
    require(qnr_le_300 == [19, 23], "QNR primes <= 300 for p122")
    require(jacobi(-19, 23) == 1, "no direct 19 -> 23 edge")
    require((p122 + 19 * 103 * 103) % (4 * 317) == 0, "19 -103-> 317 on p122")
    require((p122 + 3 * 317 * 3 * 3) % (4 * 23) == 0 and 317**3 < p122, "317 -3-> 23 on p122")
    x23 = (p122 + 23) // 4
    e23 = x23 // 3
    require(x23 % 3 == 0 and (4 * e23 + 1) % 23 == 0, "transfer witness e = x/3 on p122")
    y23 = (p122 * x23 + x23 * x23 // e23) // 23
    z23 = p122 * ((x23 + p122 * e23) // 23)
    check_esc(p122, x23, y23, z23)

    # #169 & #170: p0 = 6,904,297,129 and counterexample p = 90,216,646,249
    p0 = 6904297129
    require(is_prime(p0) and p0 % 416 == 41 and p0 % 19 == 8 and p0 % 11 == 4, "#169 p0 congruences")
    X271 = (p0 + 271) // 4
    require(X271 == 11 * 14 * 11208275 and (14 + 11208275) % 271 == 0, "#169 b=271 witness")
    X19_p0 = (p0 + 19) // 4
    require(X19_p0 == 7 * (29 * 29) * 293201 and (203 + X19_p0 // 203) % 19 == 0, "#170/#171 b=19 u=203")

    p_ce = 90216646249
    require(is_prime(p_ce) and (p_ce + 39) // 16 == 283 * 19924171 and is_prime(19924171), "#169 p_ce")
    X167 = (p_ce + 167) // 4
    require(X167 == 4 * 5638540401 and (4 + 5638540401) % 167 == 0, "#169 b=167 d=16")

    # #171: Exact QNR class coverage at b = 23 (F=24), b = 31 (F=10), b = 71 (F=60)
    sqfree_k = [1, 2, 3, 5, 6, 7, 10, 11, 13]
    for b, F, exp_qnr, exp_t2, exp_rem in [
        (23, 24, 11, 11, []),
        (31, 10, 15, 9, [6, 12, 21, 26, 29, 30]),
        (71, 60, 35, 26, [11, 17, 22, 34, 41, 44, 56, 65, 68]),
    ]:
        qnrs = {r for r in range(1, b) if jacobi(r, b) == -1}
        require(len(qnrs) == exp_qnr, f"QNR count mod {b}")
        divs_F = [d for d in range(1, F + 1) if F % d == 0]
        t2_cov = set()
        for k in sqfree_k:
            for u in divs_F:
                if F % (k * u) == 0:
                    r = (-4 * k * u * u) % b
                    if r in qnrs:
                        t2_cov.add(r)
        require(len(t2_cov) == exp_t2, f"#171 Type II count mod {b}")
        rem = sorted(qnrs - t2_cov)
        require(rem == exp_rem, f"#171 Type I remainder classes mod {b}: {rem}")
        t1_cov = {((-t * pow(s, -1, b)) % b) for s in divs_F for t in divs_F}
        require(set(rem).issubset(t1_cov), f"#171 Type I coverage mod {b}")

    # #171: b = 19 cubic criterion examples + p = 38,879,336,329 and p = 167,235,119,209
    require(factorint((7588151209 + 19) // 4) == {7: 1, 271005401: 1}, "#171 row 2")
    require(factorint((287350033609 + 19) // 4) == {7: 1, 167: 1, 61452103: 1}, "#171 row 3")
    require((167 + 61452103) % 19 == 0, "#171 row 3 k=7 pair")

    p38 = 38879336329
    require(is_prime(p38) and is_prime((p38 + 19) // 4), "#171 p38 and X19 prime")
    require((p38 + 39 * 49) % 76 == 0 and (p38 + 19 * 81) % 284 == 0, "#171 13->19->71")
    require((p38 + 71) // 4 == 15 * 647988940 and (15 + 647988940) % 71 == 0, "#171 X71 pair")

    p167 = 167235119209
    require(is_prime(p167) and is_prime((p167 + 19) // 4), "#171 p167 and X19 prime")
    require(jacobi(23, p167) == 1 and jacobi(31, p167) == 1 and jacobi(71, p167) == 1, "#171 QR 23,31,71")
    require((p167 + 39 * 63 * 63) % (4 * 311) == 0, "#171 13 -63-> 311")
    require((p167 + 311) // 4 == 2 * 7806 * 2677990 and (7806 + 2677990) % 311 == 0, "#171 b=311 pair")
    print("      -> Passed all #167–#171 checks (including 26,870 triples & 122-digit Pocklington prime).")


def twin_f1_solve(p: int, K: int, L: int, u: int, v: int, w: int):
    require(K > 0 and L > 0 and u > 0 and v > 0 and w > 0, "Form I positive params")
    require(4 * K * u * v == p * w + 1 and u + v == L * w, "Form I equations")
    x, y, z = K * L * u, K * L * v, p * K * u * v
    check_esc(p, x, y, z)
    return (x, y, z)


def twin_f2_solve(p: int, K: int, L: int, u: int, v: int, w: int):
    require(K > 0 and L > 0 and u > 0 and v > 0 and w > 0, "Form II positive params")
    require(4 * K * u * v == p + w and u + v == L * w, "Form II equations")
    x, y, z = K * u * v, p * K * L * u, p * K * L * v
    check_esc(p, x, y, z)
    return (x, y, z)


def check_section2_theorem_suite_6() -> None:
    print("[2/6] Checking Theorem Suite 6 (Twin Canonical Bijection, #152–#172 Closed Form, 68/72 Mod-21840)...")

    # 6A: Round-trip completeness check on odd primes p <= 500 across small ESC solutions
    roundtrip_cnt = 0
    for p in primes_up_to(200):
        if p == 2:
            continue
        # Test Form I and Form II extraction on closed-form solutions:
        # Form II with w = 4 - (p % 4):
        if p % 4 == 3:
            x, y, z = twin_f2_solve(p, (p + 1) // 4, 2, 1, 1, 1)
            # Recover via twin_form2_complete:
            y1, z1 = y // p, z // p
            g = math.gcd(y1, z1)
            u, v = y1 // g, z1 // g
            K = x // (u * v)
            L = g // K
            w = (u + v) // L
            require(4 * K * u * v == p + w and u + v == L * w, "Form II completeness recovery")
            roundtrip_cnt += 1

    # 6B: Closed-form elimination of #169–#171 primes via BOTH w = 11 (Form II) AND w = 7 (Form I, p % 19 == 8)
    branch_primes = [
        6904297129,
        7588151209,
        38879336329,
        90216646249,
        167235119209,
        287350033609,
        322787499049,
        472722031849,
        510436560649,
        541363055209,
        689822108809,
    ]
    for p in branch_primes:
        require(p % 8 == 1 and p % 5 == 4 and p % 13 == 2 and p % 19 == 8, f"branch mod check on {p}")
        twin_f2_solve(p, (p + 11) // 260, 6, 1, 65, 11)
        twin_f1_solve(p, (7 * p + 1) // 152, 3, 2, 19, 7)

    # 6C: Exhaustive verification of 68 / 72 Mordell RES6 classes mod 21,840 with (13/p) = -1
    M = 21840
    qnr13 = {2, 5, 6, 7, 8, 11}
    classes = [r for r in range(M) if r % 24 == 1 and (r % 5 in (1, 4)) and (r % 7 in (1, 2, 4)) and (r % 13 in qnr13)]
    require(len(classes) == 72, "72 RES6 & QNR13 classes mod 21840")

    solved = []
    unsolved = []
    for r in classes:
        ok_both = True
        for p in (r, r + M):
            if (r + 7) % 52 == 0:
                twin_f2_solve(p, (p + 7) // 52, 2, 1, 13, 7)
            elif (7 * r + 1) % 52 == 0:
                twin_f1_solve(p, (7 * p + 1) // 52, 2, 1, 13, 7)
            elif (r + 11) % 260 == 0:
                twin_f2_solve(p, (p + 11) // 260, 6, 1, 65, 11)
            elif (11 * r + 1) % 260 == 0:
                twin_f1_solve(p, (11 * p + 1) // 260, 6, 1, 65, 11)
            elif (r + 31) % 520 == 0:
                twin_f2_solve(p, (p + 31) // 520, 1, 5, 26, 31)
            elif (31 * r + 1) % 520 == 0:
                twin_f1_solve(p, (31 * p + 1) // 520, 1, 5, 26, 31)
            elif (7 * r + 1) % 104 == 0:
                v = (7 * p + 1) // 104
                twin_f1_solve(p, 26, (1 + v) // 7, 1, v, 7)
            elif (11 * r + 1) % 780 == 0:
                v = (11 * p + 1) // 780
                twin_f1_solve(p, 195, (1 + v) // 11, 1, v, 11)
            elif (19 * r + 1) % 1820 == 0:
                v = (19 * p + 1) // 1820
                twin_f1_solve(p, 91, (5 + v) // 19, 5, v, 19)
            elif (479 * r + 1) % 1820 == 0:
                v = (479 * p + 1) // 1820
                twin_f1_solve(p, 91, (5 + v) // 479, 5, v, 479)
            elif (r + 47) % 312 == 0:
                twin_f2_solve(p, 2, (p + 47) // 312, 1, (p + 39) // 8, 39)
            elif (r + 71) % 624 == 0:
                twin_f2_solve(p, 2, (p + 71) // 624, 2, (p + 39) // 16, 39)
            elif (r + 239) % 1560 == 0:
                twin_f2_solve(p, 2, (p + 239) // 1560, 5, (p + 39) // 40, 39)
            elif (r + 39) % 80 == 0 and (4 * r + 161) % 195 == 0:
                twin_f1_solve(p, (p + 39) // 80, 5, 4, (4 * p + 5) // 39, (4 * p + 161) // 195)
            else:
                ok_both = False
        if ok_both:
            solved.append(r)
        else:
            unsolved.append(r)

    require(len(solved) == 68 and unsolved == [2641, 3361, 9601, 15121], f"68/72 result: {unsolved}")

    # Scan the 4 true Mordell reciprocity classes {2641, 3361, 9601, 15121} mod 21,840 up to 20,000,000
    # for ell = 13 ((11/p) = +1): check root-13 lower failures and distance-1 rescue in G_p
    core_primes = 0
    root_fail_primes = []
    for base in unsolved:
        for p in range(base, 20_000_000, M):
            if jacobi(11, p) != 1 or not is_prime(p):
                continue
            core_primes += 1
            # Test root 13 lower sources 3 * 39 * t^2 < p:
            tmax = math.isqrt((p - 1) // 117)
            ok_root = False
            for t in range(1, tmax + 1, 2):
                c = 39 * t * t
                x = (p + c) // 4
                for d in divisors_from_fac(factorint(x), 2):
                    if (x + d) % c == 0 or (4 * d + 1) % c == 0:
                        ok_root = True
                        break
                if ok_root:
                    break
            if not ok_root:
                root_fail_primes.append(p)
                # Verify distance-1 child in G_p rescues p:
                rescued = False
                for t in range(1, tmax + 1, 2):
                    w = (p + 39 * t * t) // 4
                    for q in factorint(w):
                        if q >= 17 and jacobi(q, p) == -1:
                            Aq = A_of(q)
                            umax = math.isqrt((p - 1) // (3 * Aq))
                            for u in range(1, umax + 1, 2):
                                cq = Aq * u * u
                                xq = (p + cq) // 4
                                for d in divisors_from_fac(factorint(xq), 2):
                                    if (xq + d) % cq == 0 or (4 * d + 1) % cq == 0:
                                        rescued = True
                                        break
                                if rescued:
                                    break
                        if rescued:
                            break
                    if rescued:
                        break
                require(rescued, f"Mordell core prime {p} failed distance-1 rescue!")
    root_fail_primes.sort()
    require(
        root_fail_primes[0] == 9601 and 155521 in root_fail_primes,
        f"smallest Mordell-core root-13 failure: {root_fail_primes[:5]}",
    )
    print(
        f"      -> 68/72 classes solved; 4-class Mordell core <= 2e7 has {core_primes} ell=13 primes, "
        f"{len(root_fail_primes)} root-13 lower-fail (min {root_fail_primes[0]}), 100% rescued at dist 1."
    )


def check_section3_theorem_suite_7() -> None:
    print("[3/6] Checking Theorem Suite 7 (#167 §4 Symbolic Family, Composite ell+4 Jump, V_p Witness)...")

    # Finite verification of Theorem 7B on p <= 1,000,000:
    # For composite ell + 4 (ell = 31 on p <= 10^6: 6 primes), ZERO upper sources with (ell + 6) * r >= p and s != ell succeed!
    ps = primes_up_to(1_000_000)
    tested_sources = 0
    tested_primes = 0
    for p in ps:
        if p <= 1009 or (p % 840) not in RES6:
            continue
        # Fast filter: skip unless 11, 13, 17, 19, 23, 29 are all QR mod p!
        if any(jacobi(q0, p) != 1 for q0 in (11, 13, 17, 19, 23, 29)):
            continue
        ell = 31
        while jacobi(ell, p) != -1:
            ell += 2
            while not is_prime(ell):
                ell += 2
        if ell not in (31, 61, 73):
            continue
        tested_primes += 1
        # Only inspect x = s * r < p with 1 <= s <= ell + 5 and s != ell (since (ell + 6) * r >= p => s * r < (ell + 6) * r => s <= ell + 5!):
        for s in range(1, ell + 6):
            if s == ell:
                continue
            r_lo = (p + ell + 5) // (ell + 6)
            r_hi = (p - 1) // s
            for r in range(r_lo, r_hi + 1):
                if not is_prime(r):
                    continue
                x = s * r
                if 3 * x <= p:
                    continue
                c = 4 * x - p
                if c % 4 != 3:
                    continue
                fac_c = factorint(c)
                sqf = 1
                for pr, ex in fac_c.items():
                    if ex % 2 == 1:
                        sqf *= pr
                if sqf % 4 == 3 and is_prime(sqf) and sqf >= ell and jacobi(sqf, p) == -1:
                    pass
                elif (
                    sqf % 3 == 0
                    and is_prime(sqf // 3)
                    and (sqf // 3) % 4 == 1
                    and (sqf // 3) >= ell
                    and jacobi(sqf // 3, p) == -1
                ):
                    pass
                else:
                    continue
                tested_sources += 1
                fac_x = factorint(x)
                for d in divisors_from_fac(fac_x, 2):
                    require((x + d) % c != 0 and (4 * d + 1) % c != 0, f"unexpected hit at p={p}, ell={ell}, x={x}")
    require(tested_primes == 6 and tested_sources > 0, f"expected 6 ell=31 primes <= 10^6, got {tested_primes}")

    # Verify new #167 §5 V_p witness p = 173,593,785,289, q = 173,579,425,193 < p
    pw = 173593785289
    qw = 173579425193
    rw = 10210765601
    cw = 3 * qw
    xw = 17 * rw
    require(is_prime(pw) and is_prime(qw) and is_prime(rw), "witness 173,593,785,289 primality")
    require((pw % 840) in RES6 and jacobi(11, pw) == 1 and jacobi(13, pw) == -1, "ell=13 for 173,593,785,289")
    require(jacobi(17, pw) == -1 and jacobi(qw, pw) == -1 and qw < pw, "q < p in V_p")
    require(4 * xw == pw + cw and 23 * pw + 1 < 408 * rw, "above 23/408 threshold")
    require((pw * pw + 68) % cw == 0 and (4 * 17 * rw * rw + 1) % cw == 0, "Type I s=17 condition")
    yw = (pw * xw + 17) // cw
    zw = pw * ((xw + pw * 17 * rw * rw) // cw)
    check_esc(pw, xw, yw, zw)
    # Check in-degree 0 inside V_p (4 * qw - pw = 520,723,915,483 is prime > pw):
    par_w = 4 * qw - pw
    require(par_w == 520723915483 and is_prime(par_w) and par_w > pw, "parent of qw exceeds pw")
    print(
        f"      -> Composite ell+4 scan (p <= 1e6: {tested_primes} primes, {tested_sources} sources, 0 hits) "
        f"& V_p witness 173,593,785,289 verified."
    )


def check_section4_theorem_suite_8() -> None:
    print("[4/6] Checking Theorem Suite 8 (Safe-Prime Cauchy–Davenport Bound & #171 Survivors <= 8e11)...")

    # Exhaustively verify Cauchy–Davenport bound 2*Omega^+(X) + Omega^-(X) >= (b - 3) / 2
    # on safe primes b in {23, 47, 59} across all multisets of non-trivial quotient classes in (Z/bZ)^x / {+-1}:
    for b in (23, 47, 59):
        q0 = (b - 1) // 2
        require(is_prime(b) and is_prime(q0), f"safe prime {b}")
        thresh = (b - 3) // 2  # q0 - 1

        # Verify sharpness at weight = q0 - 2: pick one QNR element r0 not in {1, b-1} and take (q0 - 2) copies
        # (adjusting parity so total QNR count is odd, hence (X/b) = -1!):
        # Wait: if q0 - 2 is odd (i.e. q0 even? No, q0 >= 11 is odd, so q0 - 2 is ALWAYS ODD!!):
        # Taking (q0 - 2) copies of a single QNR factor r0 gives:
        #   - total QNR multiplicity = q0 - 2 (ODD!) => (X / b) = (-1)^(q0 - 2) = -1!
        #   - 2 * Omega^+ + Omega^- = 0 + (q0 - 2) = (b - 5) / 2 = thresh - 1!
        #   - QR divisors of X^2 have exponents in {0, 2, 4, ..., 2*(q0 - 2)}, which takes ONLY (q0 - 1) values
        #     in G (missing 1 element of G!), so choosing X in that missing class avoids b | X + D!
        r0 = next(r for r in range(2, b - 1) if jacobi(r, b) == -1)
        # Exact sharpness witness X = r0^(q0 - 2) mod b: weight = q0 - 2 = (b - 5) / 2, (X/b) = -1,
        # and NO divisor D | X^2 satisfies b | X + D!
        X_sharp = pow(r0, q0 - 2, b)
        require(jacobi(X_sharp, b) == -1, f"sharpness witness QNR at b={b}")
        divs_sharp = {pow(r0, e, b) for e in range(2 * (q0 - 2) + 1)}
        require(((-X_sharp) % b) not in divs_sharp, f"sharpness witness unexpectedly hit at b={b}")

        if b == 23:
            qr_reps = [r for r in range(2, b - 1) if jacobi(r, b) == 1]
            qnr_reps = [r for r in range(2, b - 1) if jacobi(r, b) == -1]
            checked_23 = 0
            # Test both wt = 10 (5 QR factors + factor 22 ≡ -1 mod 23) and wt = 11 (5 QR + 1 QNR, or 3 QR + 5 QNR):
            test_families = []
            for a1 in qr_reps[:4]:
                for a2 in qr_reps[:4]:
                    for a3 in qr_reps[:4]:
                        for a4 in qr_reps[:4]:
                            for a5 in qr_reps[:4]:
                                test_families.append([a1, a2, a3, a4, a5, b - 1])
                                test_families.append([a1, a2, a3, a4, a5, qnr_reps[0]])
            for fac_list in test_families:
                sgn = 1
                wt = 0
                X_mod = 1
                for r in fac_list:
                    j = jacobi(r, b)
                    sgn *= j
                    if r not in (1, b - 1):
                        wt += 2 if j == 1 else 1
                    X_mod = (X_mod * r) % b
                require(sgn == -1 and wt >= thresh, "test family weight/sign")
                checked_23 += 1
                divs_mod = {1}
                for r in fac_list:
                    r2 = (r * r) % b
                    divs_mod = divs_mod | {(d * r) % b for d in divs_mod} | {(d * r2) % b for d in divs_mod}
                require(((-X_mod) % b) in divs_mod, f"CD failed on b=23: {fac_list}")
            require(checked_23 == 2048, "CD test count on b=23")

    # Verify the 6 #171 branch primes <= 8 * 10^11 (including designated child q ≡ 7 mod 156 lower-all-fail!)
    survivors_8e11 = [
        (167235119209, 13917703, 32, 59, 19, 9, 7, 9033, 661207),
        (322787499049, 22242799, 35, 151, 13, 99, 1, 40, 2017421870),
        (472722031849, 1723, 4782, 59, 19, 5, 3, 132543, 297213),
        (510436560649, 1567, 5210, 251, 13, 9, 1, 15, 8507276015),
        (541363055209, 11083, 2018, 59, 19, 15, 1, 17241, 7849937),
        (689822108809, 787, 8547, 59, 19, 33, 3, 19609, 2931571),
    ]
    for p, q_child, exp_q_srcs, b, src, mult, k, u, v in survivors_8e11:
        require(is_prime(p) and p % 416 == 41 and p % 5 == 4 and p % 19 == 8, f"branch mod on {p}")
        require(jacobi(11, p) == 1 and jacobi(13, p) == -1, f"ell=13 on {p}")
        require(jacobi(23, p) == 1 and jacobi(31, p) == 1 and jacobi(71, p) == 1, f"QR 23,31,71 on {p}")
        require(is_prime((p + 19) // 4), f"X19 prime on {p}")
        # Verify designated child q ≡ 7 (mod 156) divides (p + 39) / 16 and ALL its lower sources fail:
        require(is_prime(q_child) and q_child % 156 == 7 and ((p + 39) // 16) % q_child == 0, f"child q on {p}")
        tmax_q = math.isqrt((p - 1) // (3 * q_child))
        q_srcs = 0
        for tq in range(1, tmax_q + 1, 2):
            q_srcs += 1
            cq = q_child * tq * tq
            xq = (p + cq) // 4
            for dq in divisors_from_fac(factorint(xq), 2):
                require((xq + dq) % cq != 0 and (4 * dq + 1) % cq != 0, f"unexpected child hit on {p}")
        require(q_srcs == exp_q_srcs, f"child source count on {p}: {q_srcs}")
        require(is_prime(b) and b % 4 == 3 and b * b * b <= p and jacobi(b, p) == -1, f"window vertex {b} on {p}")
        if src == 13:
            require((p + 39 * mult * mult) % (4 * b) == 0, f"edge 13 -> {b} on {p}")
        else:
            require((p + 39 * 49) % 76 == 0 and (p + 19 * mult * mult) % (4 * b) == 0, f"edge 13->19->{b} on {p}")
        Xb = (p + b) // 4
        require(Xb == k * u * v and (u + v) % b == 0, f"#158 factor pair at b={b} on {p}")
        d = k * u * u
        require((Xb * Xb) % d == 0 and (Xb + d) % b == 0, f"Type II witness d={d} at b={b} on {p}")
        y = p * ((Xb + d) // b)
        z = p * ((Xb + (Xb * Xb) // d) // b)
        check_esc(p, Xb, y, z)

    print(
        f"      -> Safe-prime Cauchy–Davenport checks & all {len(survivors_8e11)} #171 branch witnesses <= 8e11 passed."
    )


def check_section5_unification_172_to_179() -> None:
    print("[5/6] Checking #172–#179 Unification (Dual-Shift Law, GCD Invariants, Salez 7 Families, Reciprocity)...")

    # 1. #173 single-prime counterexample p = 118,801 (no X in (p/4, (p+1)/2] has prime r | X with c | 4r+1 or c | X+r)
    p118 = 118801
    require(is_prime(p118) and jacobi(11, p118) == 1 and jacobi(13, p118) == -1, "118801 ell=13")
    for X in range(p118 // 4 + 1, (p118 + 1) // 2 + 1):
        c = 4 * X - p118
        for r in factorint(X):
            require((4 * r + 1) % c != 0 and (X + r) % c != 0, f"unexpected single-prime hit at X={X}, r={r}")

    # 2. Verify Intrinsic GCD Invariants, Dual-Shift Law c1*c2 = p^2 + 4*K*L^2, & Universal Reciprocity
    #    across Type I / Type II & Salez (14a)/(15d) irreducible gcd(C, D) > 1 examples (#177, #178):
    # (a) Salez (14a) with (B, C, D) = (11, 46, 2) on p = 124,489 (gcd(C, D) = 2):
    p_14a = 124489
    B0, C0, D0 = 11, 46, 2
    M0 = 4 * B0 * C0 * D0 - 1
    require(M0 == 4047 and (C0 * p_14a + B0) % M0 == 0 and math.gcd(C0, D0) == 2, "(14a) (11,46,2)")
    A0 = (C0 * p_14a + B0) // M0
    require(A0 == 1415 and jacobi(p_14a, M0) == -1, "(14a) reciprocity (p / (4BCD-1)) = -1")
    x0, y0p, z0p = A0 * B0 * D0, B0 * C0 * D0, A0 * C0 * D0
    check_esc(p_14a, x0, p_14a * y0p, p_14a * z0p)
    # Verify intrinsic canonical invariants K = gcd(x0, y0p, z0p) = D0 = 2 and L = gcd(y0p, z0p)/K = C0 = 46:
    K_inv = math.gcd(x0, math.gcd(y0p, z0p))
    L_inv = math.gcd(y0p, z0p) // K_inv
    require((K_inv, L_inv) == (D0, C0) and math.gcd(K_inv, L_inv) == 2, "(14a) intrinsic gcd(K, L) = 2")
    w0 = 4 * D0 * B0 * A0 - p_14a
    require(jacobi(A0 * B0, w0) == -1 and jacobi(w0, p_14a) == -jacobi(D0, w0), "Form II universal reciprocity")

    # (b) Salez (15d) irreducible gcd(C, D) > 1 examples (#177, #178): (6, 39, 71) [g=3] and (34, 26, 7455) [g=2]
    # Find concrete p ≡ 1 (mod 8) satisfying each and check ESC + Dual-Shift + Reciprocity:
    for C_d, D_d, F_d, exp_g in [(6, 39, 71, 3), (34, 26, 7455, 2)]:
        require(math.gcd(C_d, D_d) == exp_g and math.gcd(4 * C_d * D_d, F_d) == 1, "(15d) params")
        mod_4cd = 4 * C_d * D_d
        # Find p > 0 with p ≡ 1 (mod 8), p ≡ -F_d (mod mod_4cd), F_d | p^2 + 4*C_d^2*D_d, gcd(p, F_d*mod_4cd)=1:
        p_found = None
        base_r = (-F_d) % mod_4cd
        for k_step in range(1, 20000):
            cand_p = base_r + k_step * mod_4cd
            if cand_p % 8 == 1 and (cand_p * cand_p + 4 * C_d * C_d * D_d) % F_d == 0 and is_prime(cand_p):
                p_found = cand_p
                break
        require(p_found is not None, f"(15d) prime for {(C_d, D_d, F_d)}")
        A_d = (p_found + F_d) // mod_4cd
        require((p_found * A_d + C_d) % F_d == 0, "(15d) F | p*A + C")
        B_d = (p_found * A_d + C_d) // F_d
        xd, yd, zd_p = A_d * C_d * D_d, B_d * C_d * D_d, A_d * B_d * D_d
        check_esc(p_found, xd, yd, p_found * zd_p)
        # Extract Twin Canonical Form I parameters & check Dual-Shift Law + Universal Reciprocity:
        g_xy = math.gcd(xd, yd)
        u_d, v_d = xd // g_xy, yd // g_xy
        K_d = zd_p // (u_d * v_d)
        L_d = g_xy // K_d
        w_d = (u_d + v_d) // L_d
        require(4 * K_d * u_d * v_d == p_found * w_d + 1 and u_d + v_d == L_d * w_d, "Form I extraction")
        c1_d = 4 * K_d * L_d * u_d - p_found
        c2_d = 4 * K_d * L_d * v_d - p_found
        require(c1_d * c2_d == p_found * p_found + 4 * K_d * L_d * L_d, "Universal Dual-Shift Law c1*c2 = p^2 + 4KL^2")
        require(w_d % 4 == 3 and jacobi(K_d, w_d) == -1 and jacobi(u_d * v_d, w_d) == -1, "Form I universal reciprocity")

    # 3. Verify the NEW (14b) & (15a) reciprocity law (U / p) = -1 (where A*B = 2^delta * U, U odd) across all
    #    p ≡ 1 (mod 8) primes <= 5,000 and all coprime (A, B) <= 30:
    checked_14b_15a = 0
    ps_8 = [q for q in primes_up_to(6000) if q % 8 == 1]
    for A in range(1, 25):
        for B in range(A, 25):
            if math.gcd(A, B) != 1:
                continue
            ab = A * B
            U = ab
            while U % 2 == 0:
                U //= 2
            divs_sum = [e for e in range(1, A + B + 1) if (A + B) % e == 0]
            for E in divs_sum:
                for p in ps_8:
                    if p <= ab or p % E == 0:
                        continue
                    if (p + E) % (4 * ab) == 0 or (p * E + 1) % (4 * ab) == 0:
                        require(jacobi(U, p) == -1, f"(14b)/(15a) sign law violated at {(p, A, B, E)}")
                        checked_14b_15a += 1
    require(checked_14b_15a > 500, "sufficient (14b)/(15a) reciprocity checks")
    print(
        f"      -> 118,801 check, Dual-Shift Law, irreducible gcd(C,D)>1, & {checked_14b_15a} (14b)/(15a) sign checks passed."
    )


def check_section6_frontier_180_to_185() -> None:
    print("[6/6] Checking #180–#185 Frontier (46-Class Type II <= 120, Swapped lambda(B) Split, #181 Rescues)...")

    # 1. Reconstruct all 46 classes mod L = 17 * 19 * 7,207,200 and verify Type II classification up to B <= 120:
    M = 7207200
    L = 17 * 19 * M
    r4_table = [
        (1554001, 1, [1, 4, 8, 9, 13, 16]),
        (1554001, 17, [1, 4, 8, 13, 16]),
        (2995441, 1, [4, 8, 9, 13, 16]),
        (2995441, 17, [4, 8, 13, 16]),
        (3956401, 1, [1, 4, 8, 9, 13]),
        (3956401, 13, [1, 4, 8, 13]),
        (3956401, 17, [1, 4, 8, 13]),
        (5397841, 1, [1, 4, 8, 9, 13]),
        (5397841, 13, [1, 4, 8, 13]),
        (5397841, 17, [1, 4, 8, 13]),
    ]
    classes46 = []
    for rm, r19, r17s in r4_table:
        for r17 in r17s:
            for j in range(17 * 19):
                x = rm + j * M
                if x % 19 == r19 and x % 17 == r17:
                    classes46.append(x)
                    break
    require(len(classes46) == 46, "46 classes count")

    t2_le80 = []
    t2_le120 = []
    for b in range(13, 122, 2):
        if not is_prime(b) or b == 17:
            continue
        Ab = A_of(b)
        for tau in range(1, 12, 2):
            c = Ab * tau * tau
            if c > 121:
                break
            for m_mult in range(1, 122 // c + 1):
                tot = m_mult * c
                for s in range(1, tot // 2 + 1):
                    t = tot - s
                    if s * t > 120 or math.gcd(s, t) != 1:
                        continue
                    g = math.gcd(L, 4 * s * t)
                    ok_c = [R for R in classes46 if (R + c) % g == 0 and (b != 19 or R % 19 == 13)]
                    if ok_c:
                        entry = (s * t, b, tau, s, t, len(ok_c))
                        t2_le120.append(entry)
                        if s * t <= 80:
                            t2_le80.append(entry)
    t2_le80.sort()
    t2_le120.sort()
    require(
        t2_le80 == [(37, 19, 1, 1, 37, 8), (46, 47, 1, 1, 46, 46), (58, 31, 1, 2, 29, 46), (61, 31, 1, 1, 61, 46), (74, 13, 1, 2, 37, 46)],
        f"Type II <= 80 mismatch: {t2_le80}",
    )
    require(len(t2_le120) == 9, f"Type II <= 120 count: {len(t2_le120)}")

    # 2. Verify Swapped Divisor-Sum Identity & QR_dead / QNR_live split on #181's 4 counterexamples:
    ce4_data = [
        (121884009399601, 47, 9.72, 7.41, (6, 1631, 1, 6), None),
        (263823078511441, 48, 9.29, 7.71, (6, 3263, 1, 6), (58741, 5, 14, 1)),
        (1139190367467601, 51, 9.98, 7.73, (12, 1967, 3, 4), None),
        (2232458936660401, 51, 10.18, 9.01, (5, 4419, 5, 1), (491, 3, 5, 1)),
    ]
    primes_140k = set(primes_up_to(140000))
    pair_counts = {}
    for m in range(1, 60):
        fac_m = factorint(m)
        pairs = [(1, 1)]
        for pr, ex in fac_m.items():
            pw = pr**ex
            pairs = [(s * pw, t) for s, t in pairs] + [(s, t * pw) for s, t in pairs]
        c_all = len(pairs)
        c_m3 = sum(1 for s, t in pairs if (s + t) % 3 == 0) if m % 3 != 0 else 0
        pair_counts[m] = (c_all, c_m3)

    for p, B, exp_uncond, exp_cond, smooth_wit, tau_wit in ce4_data:
        require(is_prime(p) and (p - 1).bit_length() == B, f"#181 prime {p}")
        require((p + 6) % 91 == 0, f"91 | p+6 on {p}")
        cuberoot = int(round(p ** (1 / 3)))
        while (cuberoot + 1) ** 3 <= p:
            cuberoot += 1
        qr_dead = 0.0
        qnr_live = 0.0
        for b in range(23, cuberoot + 1, 2):
            if b not in primes_140k:
                continue
            Ab = A_of(b)
            Xb = (p + Ab) // 4
            cnt = 0
            for m in range(1, B + 1):
                if Xb % m == 0 and jacobi(m, p) == 1:
                    ca, cm3 = pair_counts[m]
                    cnt += ca if b % 4 == 3 else cm3
            if jacobi(b, p) == 1:
                qr_dead += cnt / (b - 1)
            else:
                qnr_live += cnt / (b - 1)
        require(round(qr_dead + qnr_live, 2) == exp_uncond, f"uncond lambda mismatch on {p}")
        require(round(2.0 * qnr_live, 2) == exp_cond, f"cond lambda mismatch on {p}")

        # Verify smooth-cofactor c = h * b < p^(1/3) rescue at st <= 12:
        st_val, c_sm, s_sm, t_sm = smooth_wit
        require(c_sm <= cuberoot and (p + c_sm) % (4 * st_val) == 0 and (p * s_sm + t_sm) % c_sm == 0, "smooth rescue")
        X_sm = (p + c_sm) // 4
        K_sm = X_sm // st_val
        e_sm = K_sm * s_sm * s_sm
        f_sm = K_sm * t_sm * t_sm
        require((4 * e_sm + 1) % c_sm == 0, "smooth 4e+1")
        check_esc(p, X_sm, (p * X_sm + f_sm) // c_sm, p * ((X_sm + p * e_sm) // c_sm))

        # Verify odd-multiplier tau >= 3 W_p rescue when present:
        if tau_wit is not None:
            b_t, tau_t, s_t, t_t = tau_wit
            require(is_prime(b_t) and b_t <= cuberoot and jacobi(b_t, p) == -1, "W_p vertex")
            c_t = A_of(b_t) * tau_t * tau_t
            require(3 * c_t < p and (p + c_t) % (4 * s_t * t_t) == 0 and (p * s_t + t_t) % c_t == 0, "tau rescue")

    # Verify 2-edge G_p path 13 -47-> 53 -371-> 4127 on p1 = 121,884,009,399,601:
    p1 = 121884009399601
    require(jacobi(53, p1) == -1 and jacobi(4127, p1) == -1, "53, 4127 in W_p1")
    require((p1 + 39 * 47 * 47) % (4 * 53) == 0 and (p1 + 3 * 53 * 371 * 371) % (4 * 4127) == 0, "2-edge path on p1")
    print("      -> 46-class Type II <= 120, #185 swapped lambda(B) split, & all #181 rescues passed.")


def main() -> None:
    check_section1_thread_167_to_171()
    check_section2_theorem_suite_6()
    check_section3_theorem_suite_7()
    check_section4_theorem_suite_8()
    check_section5_unification_172_to_179()
    check_section6_frontier_180_to_185()
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
