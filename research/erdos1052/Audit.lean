import FormalConjectures.ErdosProblems.«1052»
import Mathlib

/-!
Arithmetic audit of two proposed proof steps, and the valid odd-multiple
replacement. This file does not assert the finiteness conjecture.
-/

namespace Erdos1052Audit

/-- Odd factors of a predecessor cannot divide any positive-power shift. -/
theorem common_predecessor_shift_divisor (p e d : ℕ) (hp : 1 ≤ p)
    (hd : d ∣ p - 1) (he : d ∣ p ^ e + 1) : d ∣ 2 := by
  have hm : 1 ≡ p [MOD d] := (Nat.modEq_iff_dvd' hp).2 hd
  have hh : 2 ≡ p ^ e + 1 [MOD d] := by
    simpa only [one_pow] using (hm.pow e).add (Nat.ModEq.refl 1)
  exact Nat.modEq_zero_iff_dvd.1 (hh.trans (Nat.modEq_zero_iff_dvd.2 he))

theorem minus_shift_counterexample :
    Nat.Prime 7 ∧ Nat.Prime 3 ∧ Odd 1 ∧
    3 ∣ (7 - 1 : ℕ) ∧ ¬ 3 ∣ (7 ^ 1 + 1 : ℕ) := by
  norm_num

theorem exponent_lower_bound_does_not_preserve_shift_factors :
    (1 : ℕ) ≤ 2 ∧ 3 ∣ (5 ^ 1 + 1 : ℕ) ∧ ¬ 3 ∣ (5 ^ 2 + 1 : ℕ) := by
  norm_num

theorem budget_divisibility_can_decrease :
    4 ∣ (3 ^ 1 + 1 : ℕ) ∧ ¬ 4 ∣ (3 ^ 2 + 1 : ℕ) := by
  norm_num

theorem known_example_invalidates_lower_exponent_budget :
    Erdos1052.IsUnitaryPerfect 90 ∧
    (1 + 2) * (1 + 3 ^ 2) * (1 + 5) = (2 * 90 : ℕ) ∧
    8 ∣ ((1 + 3 ^ 1) * (1 + 5) : ℕ) ∧ ¬ 8 ∣ (2 * 90 : ℕ) := by
  refine ⟨Erdos1052.isUnitaryPerfect_90, ?_⟩
  norm_num

/-- Exponent lifting is safe along odd multiples, rather than arbitrary increases. -/
theorem shift_dvd_shift_of_odd_multiple (p e k : ℕ) (hk : Odd k) :
    p ^ e + 1 ∣ p ^ (e * k) + 1 := by
  simpa only [pow_mul, one_pow] using
    (hk.nat_add_dvd_pow_add_pow (x := p ^ e) (y := 1))

theorem inherited_shift_divisor (p e k d : ℕ) (hk : Odd k)
    (hd : d ∣ p ^ e + 1) : d ∣ p ^ (e * k) + 1 :=
  hd.trans (shift_dvd_shift_of_odd_multiple p e k hk)

end Erdos1052Audit

#print axioms Erdos1052Audit.minus_shift_counterexample
#print axioms Erdos1052Audit.common_predecessor_shift_divisor
#print axioms Erdos1052Audit.exponent_lower_bound_does_not_preserve_shift_factors
#print axioms Erdos1052Audit.budget_divisibility_can_decrease
#print axioms Erdos1052Audit.known_example_invalidates_lower_exponent_budget
#print axioms Erdos1052Audit.shift_dvd_shift_of_odd_multiple
#print axioms Erdos1052Audit.inherited_shift_divisor
