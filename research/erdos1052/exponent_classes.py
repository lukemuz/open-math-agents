"""Sound necessary-condition exploration for prescribed repeated odd bases.

Unfactored cofactors and surviving exponent classes remain unresolved.
No bounded enumeration is presented as a proof of finiteness.
"""
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from math import gcd, prod
import json


def prime64(n):
    if n < 2:
        return False
    if n >= 2**64:
        raise ValueError("64-bit primality bound exceeded")
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x*x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def rho(n):
    for c in range(1, 100):
        x = y = 2
        for _ in range(20000):
            x = (x*x+c) % n
            y = (y*y+c) % n
            y = (y*y+c) % n
            g = gcd(abs(x-y), n)
            if 1 < g < n:
                return g
            if g == n:
                break
    return None


@lru_cache(None)
def factors(n):
    original = n
    found = Counter()
    for p in range(2, 1000):
        while n % p == 0:
            found[p] += 1
            n //= p

    def split(m):
        if m == 1:
            return 1
        if m >= 2**64:
            return m
        if prime64(m):
            found[m] += 1
            return 1
        d = rho(m)
        if d is None:
            return m
        return split(d)*split(m//d)

    leftover = split(n)
    assert prod(p**e for p, e in found.items())*leftover == original
    assert all(prime64(p) for p in found)
    return tuple(sorted(found.items())), leftover


def v2(n):
    assert n > 0
    return (n & -n).bit_length()-1


def closure(a, roots):
    """roots[p]=(t,d) means actual exponent is 2**t*d*odd, d odd.

    Each p in roots is assumed repeated; every other forced odd prime
    is simple. Exponents are never raised to numerical lower bounds.
    """
    assert a >= 1
    assert all(p != 2 and prime64(p) and t >= 0 and d >= 1 and d % 2
               for p, (t, d) in roots.items())
    shifts = {2: 2**a+1}
    shifts.update({p: p**(2**t*d)+1 for p, (t,d) in roots.items()})
    done = set()
    incoming = Counter()
    missing = {}
    while pending := set(shifts)-done:
        p = min(pending)
        done.add(p)
        fs, leftover = factors(shifts[p])
        if leftover != 1:
            missing[p] = str(leftover)
        for q, e in fs:
            if q == 2:
                continue
            incoming[q] += e
            if q not in roots:
                if incoming[q] > 1:
                    return {"status": "excluded", "reason": "simple-source collision",
                            "prime": q, "sources": incoming[q]}
                shifts.setdefault(q, q+1)
        budget = sum(v2(p+1) if p not in roots or roots[p][0] == 0 else 1
                     for p in shifts if p != 2)
        if budget > a+1:
            return {"status": "excluded", "reason": "exact 2-adic budget",
                    "budget": budget, "available": a+1}
        lower = Fraction(2**a+1, 2**a)*prod(Fraction(p+1,p) for p in shifts
                                                    if p != 2 and p not in roots)
        if lower > 2 or (lower == 2 and roots):
            return {"status": "excluded", "reason": "simple abundance alone",
                    "lower": str(lower)}
        if len(shifts) > 2000:
            return {"status": "unresolved", "reason": "node limit"}
    return {"status": "unresolved", "forced": sorted(p for p in shifts if p != 2),
            "incoming": dict(incoming), "budget": budget, "unfactored": missing}


KNOWN = [
    {2:1, 3:1}, {2:2, 3:1, 5:1}, {2:1, 3:2, 5:1},
    {2:6, 3:1, 5:1, 7:1, 13:1},
    {2:18, 3:1, 5:4, 7:1, 11:1, 13:1, 19:1, 37:1,
     79:1, 109:1, 157:1, 313:1}]


if __name__ == "__main__":
    validations = []
    for fs in KNOWN:
        n = prod(p**e for p,e in fs.items())
        assert prod(p**e+1 for p,e in fs.items()) == 2*n
        roots = {p: (v2(e), e//2**v2(e)) for p,e in fs.items() if p != 2 and e > 1}
        result = closure(fs[2], roots)
        assert result["status"] == "unresolved", (n,result)
        assert set(result["forced"]) <= set(fs)
        assert all(e <= fs[p] for p,e in result["incoming"].items())
        validations.append({"n": str(n), "forced": result["forced"],
                            "budget": result["budget"], "unfactored": result["unfactored"]})
    print(json.dumps({"known_example_checks": validations}), flush=True)
    results = Counter()
    survivors = []
    for p in (3,5,7,11,13):
        for t in range(6):
            for a in range(1,33):
                result = closure(a, {p:(t,1)})
                results[result.get("reason", result["status"])] += 1
                if result["status"] == "unresolved":
                    survivors.append({"a":a, "root":p, "t":t,
                                      "forced_count":len(result.get("forced",[])),
                                      "unfactored":result.get("unfactored",{})})
    print(json.dumps({"bounded_class_census":dict(results), "survivors":survivors}),flush=True)
