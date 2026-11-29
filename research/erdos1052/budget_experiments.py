"""Finite explorations, never used as proofs of unbounded claims."""

import itertools
import json
import math
from fractions import Fraction


def divisors_with_vectors(primes, cap):
    for vec in itertools.product(range(cap + 1), repeat=len(primes)):
        if any(vec):
            yield math.prod(p ** e for p, e in zip(primes, vec)), vec


def joint_budget(primes, cap=4):
    """Optimize over DISTINCT divisors, with their product dividing T.

    This relaxes the prime-power and seed conditions. Every comparison
    uses exact rational numbers. This certifies only the finite census,
    not an unbounded mathematical claim.
    """
    states = list(itertools.product(range(cap + 1), repeat=len(primes)))
    dp = {s: (Fraction(1), ()) for s in states}
    items = sorted(divisors_with_vectors(primes, cap))
    for d, vec in items:
        weight = Fraction(2*d, 2*d-1)
        for state in reversed(states):
            if all(a >= b for a, b in zip(state, vec)):
                old = tuple(a - b for a, b in zip(state, vec))
                val, chosen = dp[old]
                if val * weight > dp[state][0]:
                    dp[state] = val * weight, chosen + (d,)
    output = []
    for exps in itertools.product(range(1, cap + 1), repeat=len(primes)):
        exterior = dp[exps][1]
        lhs = math.prod(Fraction(p ** t + 1, p ** t) for p, t in zip(primes, exps))
        lhs *= math.prod(Fraction(2*d, 2*d-1) for d in exterior)
        rhs = math.prod(Fraction(2*(p+1), 2*p-1) for p in primes)
        output.append((lhs/rhs, exps, exterior))
    ratio, exps, exterior = max(output)
    return {"primes": primes, "cap": cap, "largest_ratio": str(ratio),
            "ratio_decimal": float(ratio), "exponents": exps, "exterior": exterior}


if __name__ == "__main__":
    for primes in [(3,), (5,), (3,5), (3,7), (3,5,7), (3,7,11),
                   (5,7,11), (3,11,101), (3,5,7,11), (3,5,7,11,13),
                   (3,5,7,11,13,17)]:
        cap = 4 if len(primes) <= 4 else 2
        print(json.dumps(joint_budget(primes, cap)), flush=True)
