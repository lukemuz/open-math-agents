import FormalConjectures.ErdosProblems.«1052»
import Mathlib

namespace Erdos1052Compression

lemma log_lower (x : ℝ) (hx : 1 ≤ x) :
    2 * (x - 1) / (x + 1) ≤ Real.log x := by
  let z := (x - 1) / (x + 1)
  have hz0 : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz1 : z < 1 := (div_lt_one (by linarith : 0 < x + 1)).2 (by linarith)
  have hid : (1 + z) / (1 - z) = x := by
    dsimp [z]
    field_simp
    ring
  have h := Real.sum_range_le_log_div hz0 hz1 1
  norm_num [hid, Finset.sum_range_succ] at h
  dsimp [z] at h
  calc
    2 * (x - 1) / (x + 1) = 2 * ((x - 1) / (x + 1)) := by ring
    _ ≤ Real.log x := by linarith

lemma log_upper (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ≤ (x - 1 / x) / 2 := by
  let z := (x - 1) / (x + 1)
  have hz0 : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz1 : z < 1 := (div_lt_one (by linarith : 0 < x + 1)).2 (by linarith)
  have hid : (1 + z) / (1 - z) = x := by
    dsimp [z]
    field_simp
    ring
  have h := Real.log_div_le_sum_range_add hz0 hz1 0
  norm_num [hid] at h
  have heq : z / (1 - z ^ 2) = (x - 1 / x) / 4 := by
    apply (div_eq_iff (by nlinarith : 1 - z ^ 2 ≠ 0)).2
    dsimp [z]
    have hx0 : x ≠ 0 := by linarith
    field_simp [hx0]
    ring
  rw [heq] at h
  linarith

lemma repeated_component_loss (r : ℝ) (hr : 3 ≤ r) :
    (6 / 11 : ℝ) / r ≤ Real.log ((1 + 1 / r) / (1 + 1 / r ^ 2)) := by
  let x := (1 + 1 / r) / (1 + 1 / r ^ 2)
  have hr0 : 0 < r := by linarith
  have hx : 1 ≤ x := by
    dsimp [x]
    apply (le_div_iff₀ (by positivity)).2
    have hi : 1 / r ^ 2 ≤ 1 / r := by
      apply one_div_le_one_div_of_le hr0
      nlinarith
    linarith
  have h := log_lower x hx
  have heq : 2 * (x - 1) / (x + 1) = 2 * (r - 1) / (2 * r ^ 2 + r + 1) := by
    dsimp [x]
    field_simp
    ring
  rw [heq] at h
  refine le_trans ?_ h
  apply (div_le_div_iff₀ hr0 (by positivity : 0 < 2 * r ^ 2 + r + 1)).2
  nlinarith

lemma compressed_prime_log (r : ℝ) (hr : 3 ≤ r) :
    Real.log (2 * (r + 1) / (2 * r - 1)) ≤ 3 / (2 * r) := by
  let x := 2 * (r + 1) / (2 * r - 1)
  have hr0 : 0 < r := by linarith
  have hd : 0 < 2 * r - 1 := by linarith
  have hx : 1 ≤ x := by
    dsimp [x]
    apply (le_div_iff₀ hd).2
    linarith
  have h := log_upper x hx
  have heq : (x - 1 / x) / 2 = (12 * r + 3) / (2 * ((2*r-1)*(2*r+2))) := by
    dsimp [x]
    field_simp
    ring
  rw [heq] at h
  refine le_trans h ?_
  apply (div_le_div_iff₀ (by positivity : 0 < 2 * ((2*r-1)*(2*r+2)))
    (by positivity : 0 < 2*r)).2
  nlinarith

/-- The numerical margin that pays for the nonsquarefree exterior shifts. -/
theorem compression_margin (A M : ℝ) (hA : A ≤ 2) (hM : 0 ≤ M) :
    (9 / 17 : ℝ) * (A - 1) * M ≤ (6 / 11 : ℝ) * M := by
  have h : (9 / 17 : ℝ) * (A - 1) ≤ 6 / 11 := by linarith
  exact mul_le_mul_of_nonneg_right h hM

lemma composite_shift_log (d : ℝ) (hd : 9 ≤ d) :
    Real.log (2*d/(2*d-1)) ≤ (9/17:ℝ)/d := by
  have hd0 : 0 < d := by linarith
  have hden : 0 < 2*d-1 := by linarith
  have h := Real.log_le_sub_one_of_pos (x := 2*d/(2*d-1)) (by positivity)
  have heq : 2*d/(2*d-1)-1 = 1/(2*d-1) := by field_simp; ring
  rw [heq] at h
  refine h.trans ?_
  apply (div_le_div_iff₀ hden hd0).2
  linarith

/-- Composition of the two budget estimates. The integer combinatorics
establishing its hypotheses is described separately in compression-proof.txt. -/
theorem compression_from_log_estimates (A M U F I E : ℝ)
    (hA : A ≤ 2) (hM : 0 ≤ M)
    (hI : Real.log I ≤ U - (6/11:ℝ)*M)
    (hE : Real.log E ≤ F + (9/17:ℝ)*(A-1)*M) :
    Real.log I + Real.log E ≤ U + F := by
  have h := compression_margin A M hA hM
  linarith

lemma log_boundary : (69/100:ℝ) < Real.log (2048/1025:ℝ) := by
  have h := Real.sum_range_le_log_div
    (x := (1023/3073:ℝ)) (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- Exact 0.46 consequence of a compressed abundance estimate. This theorem
does not assert that the UPN decomposition has been formalized in this file. -/
theorem reciprocal_bound_from_compression (H b : ℝ) (hb : 0 < b)
    (hbmax : b ≤ 1025/1024)
    (budget : H ≤ 1/2 → 2 ≤ b * Real.exp (3*H/2)) :
    (23/50:ℝ) < H := by
  by_cases hH : H ≤ 1/2
  · have h := Real.log_le_log (by norm_num : (0:ℝ)<2) (budget hH)
    rw [Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    have hbl := Real.log_le_log hb hbmax
    have hnum : Real.log (2048/1025:ℝ) =
        Real.log 2 - Real.log (1025/1024:ℝ) := by
      rw [← Real.log_div (by norm_num : (2:ℝ)≠0) (by norm_num : (1025/1024:ℝ)≠0)]
      norm_num
    have hl := log_boundary
    rw [hnum] at hl
    linarith
  · linarith

/-- A joint divisor budget makes least-prime choices injective on the base
part. Repeated primes are allowed only as their own singleton labels. -/
theorem base_minfac_injective (T : ℕ) (D M : Finset ℕ)
    (hD : ∀ d ∈ D, 1 < d)
    (budget : (∏ d ∈ D, d) ∣ T)
    (square : ∀ r : ℕ, r.Prime → r ∉ M → ¬ r ^ 2 ∣ T)
    (base : ∀ d ∈ D, ∀ r ∈ M, r ∣ d → d = r) :
    Set.InjOn Nat.minFac (D : Set ℕ) := by
  classical
  intro d hd e he heq
  change d ∈ D at hd
  change e ∈ D at he
  let r := d.minFac
  have hr : r.Prime := Nat.minFac_prime (by have := hD d hd; omega)
  have hrd : r ∣ d := Nat.minFac_dvd d
  have hre : r ∣ e := by rw [show r = e.minFac from heq]; exact Nat.minFac_dvd e
  by_cases hm : r ∈ M
  · exact (base d hd r hm hrd).trans (base e he r hm hre).symm
  · by_contra hne
    have hmem : e ∈ D.erase d := Finset.mem_erase.mpr ⟨Ne.symm hne, he⟩
    have hdiv : e ∣ ∏ q ∈ D.erase d, q := Finset.dvd_prod_of_mem _ hmem
    have hpair : d * e ∣ ∏ q ∈ D, q := by
      rw [← Finset.mul_prod_erase D (fun q => q) hd]
      exact Nat.mul_dvd_mul_left d hdiv
    have hsq : r ^ 2 ∣ T := by
      have hh := (mul_dvd_mul hrd hre).trans (hpair.trans budget)
      simpa only [pow_two] using hh
    exact square r hr hm hsq

theorem sum_le_cover (D R : Finset ℕ) (f : ℕ → ℝ) (rel : ℕ → ℕ → Prop)
    [DecidableRel rel]
    (hf : ∀ d ∈ D, 0 ≤ f d)
    (cover : ∀ d ∈ D, ∃ r ∈ R, rel r d) :
    ∑ d ∈ D, f d ≤ ∑ r ∈ R, ∑ d ∈ D.filter (rel r), f d := by
  classical
  calc
    ∑ d ∈ D, f d ≤ ∑ d ∈ D, ∑ r ∈ R, if rel r d then f d else 0 := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨r, hr, hrel⟩ := cover d hd
      have h := Finset.single_le_sum
        (f := fun r => if rel r d then f d else 0)
        (fun r _ => by split_ifs <;> simp_all) hr
      simpa only [if_pos hrel] using h
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_filter]

/-- Dividing each label by r gives an injection into nontrivial divisors.
This is the row estimate used to pay for the exceptional exterior shifts. -/
theorem proper_divisor_row (T r : ℕ) (K : Finset ℕ) (hT : T ≠ 0)
    (hr : 0 < r) (hK : K ⊆ T.divisors)
    (row : ∀ d ∈ K, r ∣ d ∧ d ≠ r) :
    ∑ d ∈ K, 1 / (d : ℝ) ≤
      (1 / (r : ℝ)) * ((∑ d ∈ T.divisors, 1 / (d : ℝ)) - 1) := by
  classical
  let Q := K.image (fun d => d/r)
  have hinj : ∀ d ∈ K, ∀ e ∈ K, d/r=e/r → d=e := by
    intro d hd e he h
    have hd' := Nat.mul_div_cancel' (row d hd).1
    have he' := Nat.mul_div_cancel' (row e he).1
    rw [h] at hd'
    omega
  have hQ : Q ⊆ T.divisors.erase 1 := by
    intro q hq
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨dr, dne⟩ := row d hd
    have hdT := (Nat.mem_divisors.mp (hK hd)).1
    have hdiv : d/r ∣ T := (Nat.div_dvd_of_dvd dr).trans hdT
    refine Finset.mem_erase.mpr ⟨?_, Nat.mem_divisors.mpr ⟨hdiv,hT⟩⟩
    intro heq
    have hh := Nat.mul_div_cancel' dr
    rw [heq, mul_one] at hh
    exact dne hh.symm
  have heq : (∑ d ∈ K, 1 / (d : ℝ)) =
      (1 / (r : ℝ)) * ∑ q ∈ Q, 1 / (q : ℝ) := by
    rw [Finset.mul_sum]
    dsimp only [Q]
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro d hd
    have hm : (r : ℝ) * (d/r : ℕ) = d := by
      exact_mod_cast Nat.mul_div_cancel' (row d hd).1
    rw [← hm]
    simp only [one_div, mul_inv_rev, mul_comm]
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hs := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun d : ℕ => 1 / (d : ℝ)) hQ (fun _ _ _ => by positivity)
  have hone := Nat.one_mem_divisors.mpr hT
  have hu := Finset.sum_erase_add (s := T.divisors) (fun d : ℕ => 1/(d:ℝ)) hone
  norm_num only [Nat.cast_one, div_one] at hu
  linarith

theorem divisor_row (T r : ℕ) (K : Finset ℕ) (hT : T ≠ 0)
    (hr : 0 < r) (hK : K ⊆ T.divisors) (row : ∀ d ∈ K, r ∣ d) :
    ∑ d ∈ K, 1 / (d : ℝ) ≤
      (1 / (r : ℝ)) * (∑ d ∈ T.divisors, 1 / (d : ℝ)) := by
  classical
  have hh := proper_divisor_row T r (K.erase r) hT hr
    (fun _ hd => hK (Finset.mem_of_mem_erase hd))
    (fun d hd => ⟨row d (Finset.mem_of_mem_erase hd), (Finset.mem_erase.mp hd).1⟩)
  have hs : (∑ d ∈ K, 1/(d:ℝ)) ≤ (∑ d ∈ K.erase r, 1/(d:ℝ)) + 1/(r:ℝ) := by
    by_cases hmem : r ∈ K
    · exact (Finset.sum_erase_add (s := K) (fun d : ℕ => 1/(d:ℝ)) hmem).ge
    · rw [Finset.erase_eq_of_notMem hmem]
      have hp : 0 ≤ 1/(r:ℝ) := by positivity
      linarith
  nlinarith

/-- The small reciprocal mass controls the entire divisor sum, with no
bound on the number of prime factors or their exponents. -/
theorem divisor_sum_le_two (T : ℕ) (hT : T ≠ 0)
    (small : (∑ r ∈ T.primeFactors, 1/(r:ℝ)) ≤ 1/2) :
    (∑ d ∈ T.divisors, 1/(d:ℝ)) ≤ 2 := by
  classical
  let K := T.divisors.erase 1
  let A := ∑ d ∈ T.divisors, 1/(d:ℝ)
  have cover : ∀ d ∈ K, ∃ r ∈ T.primeFactors, r ∣ d := by
    intro d hd
    obtain ⟨hne, hdiv⟩ := Finset.mem_erase.mp hd
    have hp := Nat.minFac_prime hne
    have hdT := (Nat.mem_divisors.mp hdiv).1
    exact ⟨d.minFac, Nat.mem_primeFactors.mpr
      ⟨hp,(Nat.minFac_dvd d).trans hdT,hT⟩, Nat.minFac_dvd d⟩
  have hc := sum_le_cover K T.primeFactors (fun d => 1/(d:ℝ))
    (fun r d => r ∣ d) (fun _ _ => by positivity) cover
  have hrows : (∑ r ∈ T.primeFactors, ∑ d ∈ K.filter (fun d => r∣d), 1/(d:ℝ)) ≤
      (∑ r ∈ T.primeFactors, 1/(r:ℝ))*A := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro r hr
    exact divisor_row T r (K.filter (fun d => r ∣ d)) hT
      (Nat.prime_of_mem_primeFactors hr).pos
      (fun d hd => Finset.mem_of_mem_erase (Finset.mem_filter.mp hd).1)
      (fun d hd => (Finset.mem_filter.mp hd).2)
  have hu := Finset.sum_erase_add (s := T.divisors) (fun d : ℕ => 1/(d:ℝ))
    (Nat.one_mem_divisors.mpr hT)
  norm_num only [Nat.cast_one, div_one] at hu
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => by positivity)
  have hs := mul_le_mul_of_nonneg_right small hA
  dsimp only [K, A] at hc hrows hu hA hs ⊢
  nlinarith

lemma shift_log_nonneg (d : ℝ) (hd : 1 ≤ d) :
    0 ≤ Real.log (2*d/(2*d-1)) := by
  apply Real.log_nonneg
  apply (le_div_iff₀ (by linarith : 0 < 2*d-1)).2
  linarith

lemma shift_log_antitone (x y : ℝ) (hx : 1 ≤ x) (hxy : x ≤ y) :
    Real.log (2*y/(2*y-1)) ≤ Real.log (2*x/(2*x-1)) := by
  have hy : 1 ≤ y := hx.trans hxy
  apply Real.log_le_log (show 0 < 2*y/(2*y-1) from div_pos (by linarith) (by linarith))
  apply (div_le_div_iff₀ (by linarith : 0 < 2*y-1)
    (by linarith : 0 < 2*x-1)).2
  nlinarith

theorem exterior_log_budget (T : ℕ) (D M : Finset ℕ) (hT : T ≠ 0)
    (oddPrimes : ∀ p ∈ T.primeFactors, 3 ≤ p)
    (hD : D ⊆ T.divisors.erase 1) (hM : M ⊆ T.primeFactors)
    (budget : (∏ d ∈ D, d) ∣ T)
    (square : ∀ r : ℕ, r.Prime → r ∉ M → ¬ r ^ 2 ∣ T) :
    (∑ d ∈ D, Real.log (2*(d:ℝ)/(2*(d:ℝ)-1))) ≤
      (∑ r ∈ T.primeFactors, Real.log (2*(r:ℝ)/(2*(r:ℝ)-1))) +
      (9/17:ℝ)*((∑ d ∈ T.divisors, 1/(d:ℝ))-1)*(∑ r ∈ M, 1/(r:ℝ)) := by
  classical
  let bad := D.filter (fun d => ∃ r ∈ M, r ∣ d ∧ d ≠ r)
  let base := D.filter (fun d => ¬ ∃ r ∈ M, r ∣ d ∧ d ≠ r)
  let f := fun d : ℕ => Real.log (2*(d:ℝ)/(2*(d:ℝ)-1))
  let A := ∑ d ∈ T.divisors, 1/(d:ℝ)
  have hsub : ∀ d ∈ D, d ∣ T ∧ d ≠ 1 ∧ 0 < d := by
    intro d hd
    have hh := Finset.mem_erase.mp (hD hd)
    have hv := (Nat.mem_divisors.mp hh.2).1
    exact ⟨hv,hh.1,Nat.pos_of_dvd_of_pos hv (Nat.pos_of_ne_zero hT)⟩
  have baseD : base ⊆ D := Finset.filter_subset _ _
  have badD : bad ⊆ D := Finset.filter_subset _ _
  have binj := base_minfac_injective T base M
    (fun d hd => by have := hsub d (baseD hd); omega)
    ((Finset.prod_dvd_prod_of_subset base D (fun d => d) baseD).trans budget) square
    (by
      intro d hd r hr hrd
      by_contra hne
      exact (Finset.mem_filter.mp hd).2 ⟨r,hr,hrd,hne⟩)
  have hmap : base.image Nat.minFac ⊆ T.primeFactors := by
    intro p hp
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hp
    have hd' := hsub d (baseD hd)
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime hd'.2.1,(Nat.minFac_dvd d).trans hd'.1,hT⟩
  have basebound : (∑ d ∈ base, f d) ≤ ∑ r ∈ T.primeFactors, f r := by
    calc
      (∑ d ∈ base, f d) ≤ ∑ d ∈ base, f d.minFac := by
        apply Finset.sum_le_sum
        intro d hd
        have hp : d.minFac ∈ T.primeFactors := hmap (Finset.mem_image.mpr ⟨d,hd,rfl⟩)
        exact shift_log_antitone _ _
          (by exact_mod_cast (show 1 ≤ d.minFac by have := oddPrimes _ hp; omega))
          (by exact_mod_cast Nat.minFac_le (hsub d (baseD hd)).2.2)
      _ = ∑ r ∈ base.image Nat.minFac, f r := by
        rw [Finset.sum_image (fun _ hx _ hy h => binj hx hy h)]
      _ ≤ ∑ r ∈ T.primeFactors, f r :=
        Finset.sum_le_sum_of_subset_of_nonneg hmap (fun p hp _ =>
          shift_log_nonneg _ (by exact_mod_cast (show 1 ≤ p by have := oddPrimes _ hp; omega)))
  have badcover : ∀ d ∈ bad, ∃ r ∈ M, r ∣ d ∧ d ≠ r :=
    fun d hd => (Finset.mem_filter.mp hd).2
  have badlarge : ∀ d ∈ bad, 9 ≤ d := by
    intro d hd
    obtain ⟨r,hr,hrd,hne⟩ := badcover d hd
    have hd' := hsub d (badD hd)
    have hr3 := oddPrimes r (hM hr)
    have hrp : 0 < r := by omega
    have hqT : d/r ∣ T := (Nat.div_dvd_of_dvd hrd).trans hd'.1
    have hm := Nat.mul_div_cancel' hrd
    have hq0 : 0 < d/r := by nlinarith
    have hq1 : d/r ≠ 1 := by intro hh; rw [hh,mul_one] at hm; exact hne hm.symm
    have hqp := Nat.minFac_prime hq1
    have hqmem := Nat.mem_primeFactors.mpr ⟨hqp,(Nat.minFac_dvd (d/r)).trans hqT,hT⟩
    have hl := oddPrimes _ hqmem
    have hle := Nat.minFac_le hq0
    nlinarith
  have coverbound := sum_le_cover bad M (fun d => 1/(d:ℝ))
    (fun r d => r ∣ d ∧ d ≠ r) (fun _ _ => by positivity) badcover
  have rowbounds : (∑ r ∈ M, ∑ d ∈ bad.filter (fun d => r∣d ∧ d≠r), 1/(d:ℝ)) ≤
      (A-1)*(∑ r ∈ M, 1/(r:ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    have hh := proper_divisor_row T r (bad.filter (fun d => r∣d ∧ d≠r)) hT
      (by have := oddPrimes r (hM hr); omega)
      (fun d hd => Finset.mem_of_mem_erase
        (hD (badD (Finset.mem_filter.mp hd).1)))
      (fun d hd => (Finset.mem_filter.mp hd).2)
    simpa only [A,mul_comm] using hh
  have badbound : (∑ d ∈ bad, f d) ≤ (9/17:ℝ)*(A-1)*(∑ r ∈ M,1/(r:ℝ)) := by
    calc
      (∑ d ∈ bad, f d) ≤ ∑ d ∈ bad, (9/17:ℝ)/(d:ℝ) :=
        Finset.sum_le_sum (fun d hd => composite_shift_log _ (by exact_mod_cast badlarge d hd))
      _ = (9/17:ℝ)*(∑ d ∈ bad,1/(d:ℝ)) := by rw [Finset.mul_sum]; simp [div_eq_mul_inv]
      _ ≤ (9/17:ℝ)*((A-1)*(∑ r ∈ M,1/(r:ℝ))) :=
        mul_le_mul_of_nonneg_left (coverbound.trans rowbounds) (by norm_num)
      _ = _ := by ring
  have split : (∑ d ∈ D, f d) = (∑ d ∈ bad,f d)+(∑ d ∈ base,f d) := by
    exact (Finset.sum_filter_add_sum_filter_not D _ _).symm
  change (∑ d ∈ D,f d) ≤ (∑ r ∈ T.primeFactors,f r)+_
  rw [split]
  dsimp only [A] at badbound
  linarith


/-- Repetition loss for every exponent `t ≥ 2`. -/
lemma residual_term (r : ℝ) (t : ℕ) (hr : 3 ≤ r) (ht : 2 ≤ t) :
    Real.log (1 + 1/r^t) ≤ Real.log (1 + 1/r) - (6/11:ℝ)/r := by
  have hr0 : 0 < r := by linarith
  have hpow : r^2 ≤ r^t := pow_le_pow_right₀ (by linarith) ht
  have h1 : 1/r^t ≤ 1/r^2 := one_div_le_one_div_of_le (by positivity) hpow
  have h2 : Real.log (1 + 1/r^t) ≤ Real.log (1 + 1/r^2) :=
    Real.log_le_log (by positivity) (by linarith)
  have h3 := repeated_component_loss r hr
  rw [Real.log_div (by positivity) (by positivity)] at h3
  linarith

/-- Inequality (1) of compression-proof.txt, summed over the prime factors. -/
theorem residual_log_budget (T : ℕ) (oddPrimes : ∀ p ∈ T.primeFactors, 3 ≤ p) :
    (∑ r ∈ T.primeFactors, Real.log (1 + 1/(r:ℝ)^(T.factorization r))) ≤
      (∑ r ∈ T.primeFactors, Real.log (1 + 1/(r:ℝ))) -
      (6/11:ℝ) * ∑ r ∈ T.primeFactors.filter (fun r => 2 ≤ T.factorization r),
        1/(r:ℝ) := by
  classical
  rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro r hr
  have hr3 : (3:ℝ) ≤ r := by exact_mod_cast oddPrimes r hr
  have hc : (6/11:ℝ) * (1/(r:ℝ)) = (6/11:ℝ)/r := by ring
  split_ifs with ht
  · have := residual_term r _ hr3 ht
    linarith
  · have hm := Nat.mem_primeFactors.mp hr
    have hpos : 0 < T.factorization r :=
      hm.1.factorization_pos_of_dvd hm.2.2 hm.2.1
    have h1 : T.factorization r = 1 := by omega
    rw [h1, pow_one]
    simp

lemma prod_eq_exp_sum_log (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ x ∈ s, 0 < f x) :
    ∏ x ∈ s, f x = Real.exp (∑ x ∈ s, Real.log (f x)) := by
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl (fun x hx => (Real.exp_log (hf x hx)).symm)

/-- Logarithmic form of the abstract compression proposition. -/
theorem compression_log (T : ℕ) (D : Finset ℕ) (hT : T ≠ 0)
    (oddPrimes : ∀ p ∈ T.primeFactors, 3 ≤ p)
    (hD : D ⊆ T.divisors.erase 1)
    (budget : (∏ d ∈ D, d) ∣ T)
    (small : (∑ r ∈ T.primeFactors, 1/(r:ℝ)) ≤ 1/2) :
    (∑ r ∈ T.primeFactors, Real.log (1 + 1/(r:ℝ)^(T.factorization r))) +
      (∑ d ∈ D, Real.log (2*(d:ℝ)/(2*(d:ℝ)-1))) ≤
    ∑ r ∈ T.primeFactors, Real.log (2*((r:ℝ)+1)/(2*(r:ℝ)-1)) := by
  classical
  let M := T.primeFactors.filter (fun r => 2 ≤ T.factorization r)
  have square : ∀ r : ℕ, r.Prime → r ∉ M → ¬ r^2 ∣ T := by
    intro r hr hrM hsq
    apply hrM
    have hle := (hr.pow_dvd_iff_le_factorization hT).mp hsq
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hr, (dvd_pow_self r two_ne_zero).trans hsq, hT⟩, hle⟩
  have hI := residual_log_budget T oddPrimes
  have hE := exterior_log_budget T D M hT oddPrimes hD (Finset.filter_subset _ _)
    budget square
  have hA := divisor_sum_le_two T hT small
  have hS : 0 ≤ ∑ r ∈ M, 1/(r:ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
  have hm := compression_margin _ _ hA hS
  have hsplit : (∑ r ∈ T.primeFactors, Real.log (2*((r:ℝ)+1)/(2*(r:ℝ)-1))) =
      (∑ r ∈ T.primeFactors, Real.log (1 + 1/(r:ℝ))) +
      ∑ r ∈ T.primeFactors, Real.log (2*(r:ℝ)/(2*(r:ℝ)-1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    have hr3 : (3:ℝ) ≤ r := by exact_mod_cast oddPrimes r hr
    have hr0 : (r:ℝ) ≠ 0 := by positivity
    have hd : (2*(r:ℝ)-1) ≠ 0 := (by linarith : (0:ℝ) < 2*r-1).ne'
    rw [← Real.log_mul (by positivity) (div_pos (by linarith) (by linarith)).ne']
    congr 1
    field_simp
  dsimp only [M] at hE hS hm
  linarith

theorem compressed_sum_le (T : ℕ) (oddPrimes : ∀ p ∈ T.primeFactors, 3 ≤ p) :
    (∑ r ∈ T.primeFactors, Real.log (2*((r:ℝ)+1)/(2*(r:ℝ)-1))) ≤
      3 * (∑ r ∈ T.primeFactors, 1/(r:ℝ)) / 2 := by
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro r hr
  have h := compressed_prime_log r (by exact_mod_cast oddPrimes r hr)
  calc _ ≤ 3/(2*(r:ℝ)) := h
    _ = 3*(1/(r:ℝ))/2 := by ring

/-- ABSTRACT COMPRESSION PROPOSITION (compression-proof.txt), fully checked.
`T` has only odd prime factors, `D` is a set of distinct divisors `d > 1`
of `T` whose product divides `T`, and `H = ∑_{r | T prime} 1/r ≤ 1/2`. -/
theorem abstract_compression (T : ℕ) (D : Finset ℕ) (hT : T ≠ 0)
    (oddPrimes : ∀ p ∈ T.primeFactors, 3 ≤ p)
    (hD : D ⊆ T.divisors.erase 1)
    (budget : (∏ d ∈ D, d) ∣ T)
    (small : (∑ r ∈ T.primeFactors, 1/(r:ℝ)) ≤ 1/2) :
    (∏ r ∈ T.primeFactors, (1 + 1/(r:ℝ)^(T.factorization r))) *
        (∏ d ∈ D, 2*(d:ℝ)/(2*(d:ℝ)-1)) ≤
      ∏ r ∈ T.primeFactors, 2*((r:ℝ)+1)/(2*(r:ℝ)-1) ∧
    ∏ r ∈ T.primeFactors, 2*((r:ℝ)+1)/(2*(r:ℝ)-1) ≤
      Real.exp (3 * (∑ r ∈ T.primeFactors, 1/(r:ℝ)) / 2) := by
  have rpos : ∀ r ∈ T.primeFactors, (3:ℝ) ≤ r := fun r hr => by
    exact_mod_cast oddPrimes r hr
  have dpos : ∀ d ∈ D, (1:ℝ) ≤ d := fun d hd => by
    have hh := Finset.mem_erase.mp (hD hd)
    have := Nat.pos_of_mem_divisors hh.2
    exact_mod_cast this
  rw [prod_eq_exp_sum_log _ _ (fun r hr => by have := rpos r hr; positivity),
    prod_eq_exp_sum_log _ _ (fun d hd => by
      have := dpos d hd; exact div_pos (by linarith) (by linarith)),
    prod_eq_exp_sum_log _ _ (fun r hr => by
      have := rpos r hr; exact div_pos (by linarith) (by linarith)),
    ← Real.exp_add]
  exact ⟨Real.exp_le_exp.mpr (compression_log T D hT oddPrimes hD budget small),
    Real.exp_le_exp.mpr (compressed_sum_le T oddPrimes)⟩

/-- Odd `T` supplies the odd-prime hypothesis. -/
lemma oddPrimes_of_odd (T : ℕ) (hT : Odd T) : ∀ p ∈ T.primeFactors, 3 ≤ p := by
  intro p hp
  have hm := Nat.mem_primeFactors.mp hp
  have h2 := hm.1.two_le
  have hne : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hT) (even_iff_two_dvd.mpr hm.2.1)
  omega

end Erdos1052Compression


/-! ## Application to an actual unitary perfect number

The product-formula lemmas `mem_udiv` through `sum_udiv_eq_prod` are copied
verbatim from the merged step proof
`proofs/Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H3.R1.H1.lean` of
lefttosolve2/open-math-agents, which in turn credits the merged reduction
Erdos1052.erdos_1052.R2. -/

namespace Erdos1052Compression.UPN
open Erdos1052Compression

theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_formula {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  exact hsum

theorem prod_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]

/-- `2^a (2^a+1)` divides a unitary perfect number with `a = v₂(n) > 0`. -/
theorem binary_block_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) :
    2 ^ n.factorization 2 * (2 ^ n.factorization 2 + 1) ∣ n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr ha.ne'
  have hB : (2 ^ n.factorization 2 + 1) ∣ 2 * n := by
    rw [← prod_formula hn, ← Finset.mul_prod_erase _ _ h2, add_comm]
    exact dvd_mul_right _ _
  have hodd : Odd (2 ^ n.factorization 2 + 1) :=
    Even.add_one (Nat.even_pow.mpr ⟨even_two, ha.ne'⟩)
  have hBn : (2 ^ n.factorization 2 + 1) ∣ n :=
    (Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left hB
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hodd)) (Nat.ordProj_dvd n 2) hBn

/-- An odd prime dividing `2^a+1` with `a` even and positive is `1 mod 4`. -/
theorem mod_four_of_dvd (p a : ℕ) (hp : p.Prime) (ha : Even a) (ha0 : 0 < a)
    (hd : p ∣ 2 ^ a + 1) : p % 4 = 1 := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    have := (Nat.dvd_add_right (dvd_pow_self 2 ha0.ne')).mp hd
    omega
  obtain ⟨k, rfl⟩ := ha
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨2 ^ k, ?_⟩
    have h0 : ((2 ^ (k + k) + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    rw [pow_add] at h0
    linear_combination -h0
  have h3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  rcases hp.eq_two_or_odd with h | h
  · exact absurd h hp2
  · omega

/-- The exterior label `d = (x+1)/2` of the component `x = p^{v_p(n)}`. -/
def lab (n p : ℕ) : ℕ := (p ^ n.factorization p + 1) / 2

theorem abund_identity {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + 1/(p:ℝ)^(n.factorization p)) = 2 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h1 : (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℝ)) = 2 * n := by
    exact_mod_cast prod_formula hn
  have h2 : (∏ p ∈ n.primeFactors, (p:ℝ) ^ n.factorization p) = n := by
    exact_mod_cast prod_pow_self hn0
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn0
  calc ∏ p ∈ n.primeFactors, (1 + 1/(p:ℝ)^(n.factorization p))
      = ∏ p ∈ n.primeFactors,
          ((1 + p ^ n.factorization p : ℕ) : ℝ) / (p:ℝ) ^ n.factorization p := by
        apply Finset.prod_congr rfl
        intro p hp
        have hp0 : (p:ℝ) ^ n.factorization p ≠ 0 :=
          pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
        push_cast
        field_simp
        ring
    _ = (2 * n) / n := by rw [Finset.prod_div_distrib, h1, h2]
    _ = 2 := by field_simp

/-- Core application: for even positive `a = v₂(n)` and `n = 2^a(2^a+1)T`,
`H ≤ 1/2` forces `2 ≤ (1+2^{-a}) exp(3H/2)`. -/
theorem upn_compression_core {n a T : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha_def : n.factorization 2 = a) (ha : Even a) (ha0 : 0 < a)
    (hnT : n = 2 ^ a * (2 ^ a + 1) * T)
    (small : (∑ r ∈ T.primeFactors, 1/(r:ℝ)) ≤ 1/2) :
    2 ≤ (1 + 1/(2:ℝ)^a) * Real.exp (3 * (∑ r ∈ T.primeFactors, 1/(r:ℝ)) / 2) := by
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  have hT0 : T ≠ 0 := by rintro rfl; rw [mul_zero] at hnT; exact hn0 hnT
  have hTodd : Odd T := by
    by_contra hT
    rw [Nat.not_odd_iff_even] at hT
    obtain ⟨k, hk⟩ := hT
    have hdv : 2 ^ (n.factorization 2 + 1) ∣ n :=
      ⟨(2 ^ a + 1) * k, by rw [ha_def]; rw [hnT, hk]; ring⟩
    exact Nat.pow_succ_factorization_not_dvd hn0 Nat.prime_two hdv
  have hTdvd : T ∣ n := ⟨2 ^ a * (2 ^ a + 1), by rw [hnT]; ring⟩
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr (by rw [ha_def]; omega)
  -- odd-part identity
  have hodd_prod : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
      2 ^ (a + 1) * T := by
    have hf := prod_formula hn
    rw [← Finset.mul_prod_erase _ _ h2, ha_def] at hf
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (2 ^ a))
    calc (2 ^ a + 1) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)
        = 2 * n := by rw [← hf]; ring
      _ = (2 ^ a + 1) * (2 ^ (a + 1) * T) := by rw [hnT]; ring
  have hTsub : T.primeFactors ⊆ n.primeFactors.erase 2 := by
    intro r hr
    refine Finset.mem_erase.mpr ⟨?_, Nat.primeFactors_mono hTdvd hn0 hr⟩
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hTodd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hr))
  let X := (n.primeFactors.erase 2) \ T.primeFactors
  -- arithmetic of the exterior components
  have ext : ∀ p ∈ X, p.Prime ∧ n.factorization p ≠ 0 ∧
      2 * lab n p = p ^ n.factorization p + 1 ∧ lab n p % 2 = 1 ∧ lab n p ≠ 1 := by
    intro p hpX
    obtain ⟨hpe, hpT⟩ := Finset.mem_sdiff.mp hpX
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hpe
    have hp := Nat.prime_of_mem_primeFactors hpn
    have he : n.factorization p ≠ 0 :=
      (hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpn)).ne'
    have hpB : p ∣ 2 ^ a + 1 := by
      have hdn : p ∣ 2 ^ a * (2 ^ a + 1) * T := hnT ▸ Nat.dvd_of_mem_primeFactors hpn
      rcases (Nat.Prime.dvd_mul hp).mp hdn with h | h
      · rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
            (hp.dvd_of_dvd_pow h')) hp2
        · exact h'
      · exact absurd (Nat.mem_primeFactors.mpr ⟨hp, h, hT0⟩) hpT
    have h4 := mod_four_of_dvd p a hp ha ha0 hpB
    have hx4 : p ^ n.factorization p % 4 = 1 := by rw [Nat.pow_mod, h4, one_pow]; rfl
    have hx1 : 1 < p ^ n.factorization p := Nat.one_lt_pow he hp.one_lt
    refine ⟨hp, he, ?_⟩
    unfold lab
    generalize p ^ n.factorization p = x at hx4 hx1 ⊢
    omega
  have inj : Set.InjOn (lab n) (X : Set ℕ) := by
    intro p hp q hq hpq
    obtain ⟨pp, pe, p2, -⟩ := ext p hp
    obtain ⟨qp, qe, q2, -⟩ := ext q hq
    have hx : p ^ n.factorization p = q ^ n.factorization q := by
      have : 2 * lab n p = 2 * lab n q := by rw [hpq]
      omega
    have hpd : p ∣ q ^ n.factorization q := hx ▸ dvd_pow_self p pe
    exact (Nat.prime_dvd_prime_iff_eq pp qp).mp (pp.dvd_of_dvd_pow hpd)
  let D := X.image (lab n)
  have hprodD : ∏ d ∈ D, d = ∏ p ∈ X, lab n p := Finset.prod_image inj
  -- the joint exterior budget
  have budget : (∏ d ∈ D, d) ∣ T := by
    rw [hprodD]
    have h1 : ∏ p ∈ X, lab n p ∣ ∏ p ∈ X, (1 + p ^ n.factorization p) :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun p hp =>
        Dvd.intro 2 (by have := (ext p hp).2.2.1; omega))
    have h2' : ∏ p ∈ X, (1 + p ^ n.factorization p) ∣ 2 ^ (a + 1) * T := by
      rw [← hodd_prod]
      exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset
    have h3 : Nat.Coprime (∏ p ∈ X, lab n p) (2 ^ (a + 1)) :=
      Nat.Coprime.prod_left (fun p hp => Nat.Coprime.pow_right _
        (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (ext p hp).2.2.2.1)))
    exact h3.dvd_of_dvd_mul_left (h1.trans h2')
  have hD : D ⊆ T.divisors.erase 1 := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    refine Finset.mem_erase.mpr ⟨(ext p hp).2.2.2.2, Nat.mem_divisors.mpr ⟨?_, hT0⟩⟩
    exact (Finset.dvd_prod_of_mem _ hd).trans budget
  obtain ⟨hc1, hc2⟩ := abstract_compression T D hT0 (oddPrimes_of_odd T hTodd) hD budget small
  -- real abundance split  2 = g(2) * E * I
  let g := fun p : ℕ => 1 + 1/(p:ℝ)^(n.factorization p)
  have hab := abund_identity hn
  rw [← Finset.mul_prod_erase _ _ h2, ← Finset.prod_sdiff hTsub] at hab
  change g 2 * ((∏ p ∈ X, g p) * ∏ p ∈ T.primeFactors, g p) = 2 at hab
  have hg2 : g 2 = 1 + 1/(2:ℝ)^a := by simp only [g, ha_def]; push_cast; ring
  have hgpos : ∀ p, 0 ≤ g p := fun p => by positivity
  have hI : ∏ p ∈ T.primeFactors, g p ≤
      ∏ r ∈ T.primeFactors, (1 + 1/(r:ℝ)^(T.factorization r)) := by
    apply Finset.prod_le_prod (fun _ _ => hgpos _)
    intro r hr
    have hle : T.factorization r ≤ n.factorization r :=
      ((Nat.factorization_le_iff_dvd hT0 hn0).mpr hTdvd) r
    have h1r : (1:ℝ) ≤ r := by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).one_lt.le
    have := one_div_pow_le_one_div_pow_of_le h1r hle
    simp only [g]
    linarith
  have hE : ∏ p ∈ X, g p = ∏ d ∈ D, 2*(d:ℝ)/(2*(d:ℝ)-1) := by
    rw [Finset.prod_image inj]
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨pp, -, p2, -⟩ := ext p hp
    have hc : (2:ℝ) * (lab n p : ℝ) = (p:ℝ) ^ n.factorization p + 1 := by exact_mod_cast p2
    have hx : (p:ℝ) ^ n.factorization p ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr pp.ne_zero)
    simp only [g]
    rw [hc, add_sub_cancel_right]
    field_simp
  have hb0 : 0 ≤ 1 + 1/(2:ℝ)^a := by positivity
  have hE0 : 0 ≤ ∏ p ∈ X, g p := Finset.prod_nonneg (fun _ _ => hgpos _)
  calc (2:ℝ) = g 2 * ((∏ p ∈ X, g p) * ∏ p ∈ T.primeFactors, g p) := hab.symm
    _ ≤ (1 + 1/(2:ℝ)^a) * ((∏ p ∈ X, g p) *
          ∏ r ∈ T.primeFactors, (1 + 1/(r:ℝ)^(T.factorization r))) := by
        rw [hg2]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI hE0) hb0
    _ = (1 + 1/(2:ℝ)^a) * ((∏ r ∈ T.primeFactors, (1 + 1/(r:ℝ)^(T.factorization r))) *
          ∏ d ∈ D, 2*(d:ℝ)/(2*(d:ℝ)-1)) := by rw [hE]; ring
    _ ≤ (1 + 1/(2:ℝ)^a) * ∏ r ∈ T.primeFactors, 2*((r:ℝ)+1)/(2*(r:ℝ)-1) :=
        mul_le_mul_of_nonneg_left hc1 hb0
    _ ≤ _ := mul_le_mul_of_nonneg_left hc2 hb0

/-- Decomposition `n = 2^a (2^a+1) T` with `T = n / (2^a (2^a+1))`. -/
theorem upn_decomp {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha0 : 0 < n.factorization 2) :
    n = 2 ^ n.factorization 2 * (2 ^ n.factorization 2 + 1) *
      (n / (2 ^ n.factorization 2 * (2 ^ n.factorization 2 + 1))) :=
  (Nat.mul_div_cancel' (binary_block_dvd hn ha0)).symm

/-- MAIN PARTIAL RESULT (unconditional, for an actual unitary perfect number).
If `a = v₂(n)` is even and positive and `T = n / (2^a (2^a+1))`, then
`H = ∑_{r | T prime} 1/r ≥ (2/3) log(2/(1+2^{-a}))`. -/
theorem upn_reciprocal_log_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Even (n.factorization 2)) (ha0 : 0 < n.factorization 2) :
    (2/3:ℝ) * Real.log (2 / (1 + 1/(2:ℝ)^(n.factorization 2))) ≤
      ∑ r ∈ (n / (2 ^ n.factorization 2 * (2 ^ n.factorization 2 + 1))).primeFactors,
        1/(r:ℝ) := by
  set H := ∑ r ∈ (n / (2 ^ n.factorization 2 * (2 ^ n.factorization 2 + 1))).primeFactors,
    1/(r:ℝ)
  have hb1 : (1:ℝ) ≤ 1 + 1/(2:ℝ)^(n.factorization 2) := by
    have : (0:ℝ) ≤ 1/(2:ℝ)^(n.factorization 2) := by positivity
    linarith
  have hb0 : (0:ℝ) < 1 + 1/(2:ℝ)^(n.factorization 2) := by linarith
  rw [Real.log_div (by norm_num) hb0.ne']
  by_cases hH : H ≤ 1/2
  · have h := upn_compression_core hn rfl ha ha0 (upn_decomp hn ha0) hH
    have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2) h
    rw [Real.log_mul hb0.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    linarith
  · have hlb : 0 ≤ Real.log (1 + 1/(2:ℝ)^(n.factorization 2)) := Real.log_nonneg hb1
    have h2 := Real.log_two_lt_d9
    norm_num at h2
    linarith

/-- The 0.46 corollary for even `a = v₂(n) ≥ 10`, unconditional in Lean. -/
theorem upn_reciprocal_gt {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Even (n.factorization 2)) (ha10 : 10 ≤ n.factorization 2) :
    (23/50:ℝ) <
      ∑ r ∈ (n / (2 ^ n.factorization 2 * (2 ^ n.factorization 2 + 1))).primeFactors,
        1/(r:ℝ) := by
  have ha0 : 0 < n.factorization 2 := by omega
  apply reciprocal_bound_from_compression _ (1 + 1/(2:ℝ)^(n.factorization 2)) (by positivity)
  · have := one_div_pow_le_one_div_pow_of_le (a := (2:ℝ)) (by norm_num) ha10
    norm_num at this ⊢
    linarith
  · exact upn_compression_core hn rfl ha ha0 (upn_decomp hn ha0)

/-! ### Odd binary exponent -/

lemma prime_pow_eq {p q e f : ℕ} (hp : p.Prime) (hq : q.Prime) (he : e ≠ 0)
    (h : p ^ e = q ^ f) : p = q :=
  (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow (h ▸ dvd_pow_self p he))

/-- For odd `a`, `-2` is a square modulo every prime of `2^a+1`. -/
theorem mod_eight_of_dvd (p a : ℕ) (hp : p.Prime) (ha : Odd a)
    (hd : p ∣ 2 ^ a + 1) : p % 8 = 1 ∨ p % 8 = 3 := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h1 : a ≠ 0 := by obtain ⟨k, rfl⟩ := ha; omega
    have := (Nat.dvd_add_right (dvd_pow_self 2 h1)).mp hd
    omega
  obtain ⟨k, rfl⟩ := ha
  have hsq : IsSquare (-2 : ZMod p) := by
    refine ⟨2 * 2 ^ k, ?_⟩
    have h0 : ((2 ^ (2 * k + 1) + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    linear_combination -2 * h0
  exact (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq

theorem pow_mod_eight (p e : ℕ) (h : p % 8 = 1 ∨ p % 8 = 3) :
    p ^ e % 8 = 1 ∨ p ^ e % 8 = 3 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h1 | h1 <;> rcases h with h2 | h2 <;> simp [h1, h2]

lemma shift4_log (d : ℝ) (hd : 3 ≤ d) :
    Real.log (4*d/(4*d-1)) ≤ (3/11:ℝ)/d := by
  have hd0 : 0 < d := by linarith
  have hden : 0 < 4*d-1 := by linarith
  have h := Real.log_le_sub_one_of_pos (x := 4*d/(4*d-1)) (by positivity)
  have heq : 4*d/(4*d-1)-1 = 1/(4*d-1) := by field_simp; ring
  rw [heq] at h
  refine h.trans ?_
  apply (div_le_div_iff₀ hden hd0).2
  linarith

lemma shift4_le_shift2 (d : ℝ) (hd : 1 ≤ d) :
    4*d/(4*d-1) ≤ 2*d/(2*d-1) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

/-- Shared decomposition facts, valid for either parity of `a > 0`. -/
theorem upn_setup {n a T : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha_def : n.factorization 2 = a) (ha0 : 0 < a)
    (hnT : n = 2 ^ a * (2 ^ a + 1) * T) :
    T ≠ 0 ∧ Odd T ∧ T ∣ n ∧ 2 ∈ n.primeFactors ∧
    ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 ^ (a + 1) * T ∧
    T.primeFactors ⊆ n.primeFactors.erase 2 ∧
    (∀ p ∈ (n.primeFactors.erase 2) \ T.primeFactors,
       p.Prime ∧ n.factorization p ≠ 0 ∧ p ∣ 2 ^ a + 1) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hT0 : T ≠ 0 := by rintro rfl; rw [mul_zero] at hnT; exact hn0 hnT
  have hTodd : Odd T := by
    by_contra hT
    rw [Nat.not_odd_iff_even] at hT
    obtain ⟨k, hk⟩ := hT
    have hdv : 2 ^ (n.factorization 2 + 1) ∣ n :=
      ⟨(2 ^ a + 1) * k, by rw [ha_def]; rw [hnT, hk]; ring⟩
    exact Nat.pow_succ_factorization_not_dvd hn0 Nat.prime_two hdv
  have hTdvd : T ∣ n := ⟨2 ^ a * (2 ^ a + 1), by rw [hnT]; ring⟩
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr (by rw [ha_def]; omega)
  refine ⟨hT0, hTodd, hTdvd, h2, ?_, ?_, ?_⟩
  · have hf := prod_formula hn
    rw [← Finset.mul_prod_erase _ _ h2, ha_def] at hf
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (2 ^ a))
    calc (2 ^ a + 1) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)
        = 2 * n := by rw [← hf]; ring
      _ = (2 ^ a + 1) * (2 ^ (a + 1) * T) := by rw [hnT]; ring
  · intro r hr
    refine Finset.mem_erase.mpr ⟨?_, Nat.primeFactors_mono hTdvd hn0 hr⟩
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hTodd)
      (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hr))
  · intro p hpX
    obtain ⟨hpe, hpT⟩ := Finset.mem_sdiff.mp hpX
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hpe
    have hp := Nat.prime_of_mem_primeFactors hpn
    refine ⟨hp, (hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpn)).ne', ?_⟩
    have hdn : p ∣ 2 ^ a * (2 ^ a + 1) * T := hnT ▸ Nat.dvd_of_mem_primeFactors hpn
    rcases (Nat.Prime.dvd_mul hp).mp hdn with h | h
    · rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (hp.dvd_of_dvd_pow h')) hp2
      · exact h'
    · exact absurd (Nat.mem_primeFactors.mpr ⟨hp, h, hT0⟩) hpT

/-- The label `(x+1)/4` of an exterior component `x ≡ 3 mod 8`. -/
def lab4 (n p : ℕ) : ℕ := (p ^ n.factorization p + 1) / 4

lemma prodF_nonneg (s : Finset ℕ) (h : ∀ d ∈ s, 1 ≤ d) :
    0 ≤ ∏ d ∈ s, 2*(d:ℝ)/(2*(d:ℝ)-1) :=
  Finset.prod_nonneg (fun d hd => by
    have : (1:ℝ) ≤ d := by exact_mod_cast h d hd
    exact (div_pos (by linarith) (by linarith)).le)

lemma prodG_nonneg (s : Finset ℕ) (h : ∀ d ∈ s, 1 ≤ d) :
    0 ≤ ∏ d ∈ s, 4*(d:ℝ)/(4*(d:ℝ)-1) :=
  Finset.prod_nonneg (fun d hd => by
    have : (1:ℝ) ≤ d := by exact_mod_cast h d hd
    exact (div_pos (by linarith) (by linarith)).le)

/-- Core odd-`a` application. Compared with the even case there are two new
costs: the possible component `x = 3` (factor `4/3`, no label), and labels
shared by an `x ≡ 1 mod 8` and an `x ≡ 3 mod 8` component, which force
`d² ∣ T` and are charged to the repeated primes. -/
theorem upn_compression_core_odd {n a T : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha_def : n.factorization 2 = a) (ha : Odd a)
    (hnT : n = 2 ^ a * (2 ^ a + 1) * T)
    (small : (∑ r ∈ T.primeFactors, 1/(r:ℝ)) ≤ 1/2) :
    2 ≤ (1 + 1/(2:ℝ)^a) * ((4/3) *
      Real.exp (45 * (∑ r ∈ T.primeFactors, 1/(r:ℝ)) / 22)) := by
  classical
  have ha0 : 0 < a := ha.pos
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨hT0, hTodd, hTdvd, h2, hodd_prod, hTsub, extB⟩ := upn_setup hn ha_def ha0 hnT
  set H := ∑ r ∈ T.primeFactors, 1/(r:ℝ) with hH
  set X := (n.primeFactors.erase 2) \ T.primeFactors with hX
  have ext : ∀ p ∈ X, p.Prime ∧ n.factorization p ≠ 0 ∧
      (p ^ n.factorization p % 8 = 1 ∨ p ^ n.factorization p % 8 = 3) ∧
      1 < p ^ n.factorization p := by
    intro p hp
    obtain ⟨hpp, he, hB⟩ := extB p hp
    exact ⟨hpp, he, pow_mod_eight _ _ (mod_eight_of_dvd p a hpp ha hB),
      Nat.one_lt_pow he hpp.one_lt⟩
  set X1 := X.filter (fun p => p ^ n.factorization p % 8 = 1) with hX1
  set Xr := X.filter (fun p => ¬ p ^ n.factorization p % 8 = 1) with hXr
  set X0 := Xr.filter (fun p => p ^ n.factorization p = 3) with hX0
  set X3 := Xr.filter (fun p => ¬ p ^ n.factorization p = 3) with hX3
  have mX1 : ∀ p ∈ X1, p ∈ X ∧ p ^ n.factorization p % 8 = 1 :=
    fun p hp => Finset.mem_filter.mp hp
  have mX3 : ∀ p ∈ X3, p ∈ X ∧ ¬ p ^ n.factorization p % 8 = 1 ∧
      ¬ p ^ n.factorization p = 3 := fun p hp => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have e1 : ∀ p ∈ X1, 2 * lab n p = p ^ n.factorization p + 1 ∧
      lab n p % 2 = 1 ∧ 5 ≤ lab n p := by
    intro p hp
    obtain ⟨hpX, h8⟩ := mX1 p hp
    have := (ext p hpX).2.2.2
    unfold lab
    omega
  have e3 : ∀ p ∈ X3, 4 * lab4 n p = p ^ n.factorization p + 1 ∧
      lab4 n p % 2 = 1 ∧ 3 ≤ lab4 n p := by
    intro p hp
    obtain ⟨hpX, h1, h3⟩ := mX3 p hp
    have := (ext p hpX).2.2
    unfold lab4
    omega
  have inj1 : Set.InjOn (lab n) (X1 : Set ℕ) := by
    intro p hp q hq hpq
    have hp' := e1 p hp; have hq' := e1 q hq
    have hx : p ^ n.factorization p = q ^ n.factorization q := by
      have : 2 * lab n p = 2 * lab n q := by rw [hpq]
      omega
    exact prime_pow_eq (ext p (mX1 p hp).1).1 (ext q (mX1 q hq).1).1
      (ext p (mX1 p hp).1).2.1 hx
  have inj3 : Set.InjOn (lab4 n) (X3 : Set ℕ) := by
    intro p hp q hq hpq
    have hp' := e3 p hp; have hq' := e3 q hq
    have hx : p ^ n.factorization p = q ^ n.factorization q := by
      have : 4 * lab4 n p = 4 * lab4 n q := by rw [hpq]
      omega
    exact prime_pow_eq (ext p (mX3 p hp).1).1 (ext q (mX3 q hq).1).1
      (ext p (mX3 p hp).1).2.1 hx
  set D1 := X1.image (lab n) with hD1
  set D3 := X3.image (lab4 n) with hD3
  set D := D1 ∪ D3 with hD
  -- joint divisibility of the two label families
  have hX13 : Disjoint X1 X3 := by
    rw [Finset.disjoint_left]
    intro p h1 h3
    exact (mX3 p h3).2.1 (mX1 p h1).2
  have hsub13 : X1 ∪ X3 ⊆ n.primeFactors.erase 2 := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (Finset.mem_sdiff.mp (mX1 p h).1).1
    · exact (Finset.mem_sdiff.mp (mX3 p h).1).1
  have joint : (∏ d ∈ D1, d) * (∏ d ∈ D3, d) ∣ T := by
    rw [Finset.prod_image inj1, Finset.prod_image inj3]
    have h1 : (∏ p ∈ X1, lab n p) * (∏ p ∈ X3, lab4 n p) ∣
        ∏ p ∈ X1 ∪ X3, (1 + p ^ n.factorization p) := by
      rw [Finset.prod_union hX13]
      exact mul_dvd_mul
        (Finset.prod_dvd_prod_of_dvd _ _ (fun p hp =>
          Dvd.intro 2 (by have := (e1 p hp).1; omega)))
        (Finset.prod_dvd_prod_of_dvd _ _ (fun p hp =>
          Dvd.intro 4 (by have := (e3 p hp).1; omega)))
    have h2' : ∏ p ∈ X1 ∪ X3, (1 + p ^ n.factorization p) ∣ 2 ^ (a + 1) * T := by
      rw [← hodd_prod]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub13
    have h3 : Nat.Coprime ((∏ p ∈ X1, lab n p) * (∏ p ∈ X3, lab4 n p)) (2 ^ (a + 1)) :=
      Nat.Coprime.mul_left
        (Nat.Coprime.prod_left (fun p hp => Nat.Coprime.pow_right _
          (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (e1 p hp).2.1))))
        (Nat.Coprime.prod_left (fun p hp => Nat.Coprime.pow_right _
          (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (e3 p hp).2.1))))
    exact h3.dvd_of_dvd_mul_left (h1.trans h2')
  have budget : (∏ d ∈ D, d) ∣ T := by
    refine (Dvd.intro (∏ d ∈ D1 ∩ D3, d) ?_).trans joint
    exact Finset.prod_union_inter
  have dlarge : ∀ d ∈ D, 3 ≤ d := by
    intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h; have := (e1 p hp).2.2; omega
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h; exact (e3 p hp).2.2
  have hDsub : D ⊆ T.divisors.erase 1 := by
    intro d hd
    refine Finset.mem_erase.mpr ⟨by have := dlarge d hd; omega,
      Nat.mem_divisors.mpr ⟨(Finset.dvd_prod_of_mem _ hd).trans budget, hT0⟩⟩
  obtain ⟨hc1, hc2⟩ := abstract_compression T D hT0 (oddPrimes_of_odd T hTodd)
    hDsub budget small
  -- collisions: labels shared by both families
  set C := D3.filter (fun d => d ∈ D1) with hC
  set M := T.primeFactors.filter (fun r => 2 ≤ T.factorization r) with hM
  have Cin3 : ∀ d ∈ C, d ∈ D3 := fun d hd => (Finset.mem_filter.mp hd).1
  have Csq : ∀ d ∈ C, d * d ∣ T := by
    intro d hd
    obtain ⟨h3, h1⟩ := Finset.mem_filter.mp hd
    exact (mul_dvd_mul (Finset.dvd_prod_of_mem _ h1) (Finset.dvd_prod_of_mem _ h3)).trans joint
  have Cbig : ∀ d ∈ C, 3 ≤ d := fun d hd => dlarge d (Finset.mem_union_right _ (Cin3 d hd))
  have Csum : (∑ d ∈ C, 1/(d:ℝ)) ≤ 2 * H := by
    have cover : ∀ d ∈ C, ∃ r ∈ M, r ∣ d := by
      intro d hd
      have hne : d ≠ 1 := by have := Cbig d hd; omega
      have hp := Nat.minFac_prime hne
      have hsq : d.minFac ^ 2 ∣ T := by
        rw [pow_two]
        exact (mul_dvd_mul (Nat.minFac_dvd d) (Nat.minFac_dvd d)).trans (Csq d hd)
      exact ⟨d.minFac, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hp, (dvd_pow_self _ two_ne_zero).trans hsq, hT0⟩,
        (hp.pow_dvd_iff_le_factorization hT0).mp hsq⟩, Nat.minFac_dvd d⟩
    have hc := sum_le_cover C M (fun d => 1/(d:ℝ)) (fun r d => r ∣ d)
      (fun _ _ => by positivity) cover
    have hA := divisor_sum_le_two T hT0 small
    have hCdiv : C ⊆ T.divisors := fun d hd =>
      Finset.mem_of_mem_erase (hDsub (Finset.mem_union_right _ (Cin3 d hd)))
    have hrows : (∑ r ∈ M, ∑ d ∈ C.filter (fun d => r ∣ d), 1/(d:ℝ)) ≤
        ∑ r ∈ M, (1/(r:ℝ)) * 2 := by
      apply Finset.sum_le_sum
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
      have h := divisor_row T r (C.filter (fun d => r ∣ d)) hT0 hrp.pos
        (fun d hd => hCdiv (Finset.mem_filter.mp hd).1)
        (fun d hd => (Finset.mem_filter.mp hd).2)
      have : (0:ℝ) ≤ 1/(r:ℝ) := by positivity
      nlinarith
    have hMH : (∑ r ∈ M, 1/(r:ℝ)) ≤ H :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => by positivity)
    rw [← Finset.sum_mul] at hrows
    linarith
  have Cprod : (∏ d ∈ C, 4*(d:ℝ)/(4*(d:ℝ)-1)) ≤ Real.exp (6 * H / 11) := by
    rw [prod_eq_exp_sum_log _ _ (fun d hd => by
      have : (3:ℝ) ≤ d := by exact_mod_cast Cbig d hd
      exact div_pos (by linarith) (by linarith))]
    apply Real.exp_le_exp.mpr
    calc (∑ d ∈ C, Real.log (4*(d:ℝ)/(4*(d:ℝ)-1)))
        ≤ ∑ d ∈ C, (3/11:ℝ) * (1/(d:ℝ)) :=
          Finset.sum_le_sum (fun d hd => by
            have h := shift4_log d (by exact_mod_cast Cbig d hd)
            calc _ ≤ (3/11:ℝ)/d := h
              _ = _ := by ring)
      _ = (3/11:ℝ) * ∑ d ∈ C, 1/(d:ℝ) := by rw [Finset.mul_sum]
      _ ≤ 6 * H / 11 := by linarith
  -- real abundance split  2 = g(2) * (E1 * (E0 * E3)) * I
  let g := fun p : ℕ => 1 + 1/(p:ℝ)^(n.factorization p)
  have hab := abund_identity hn
  rw [← Finset.mul_prod_erase _ _ h2, ← Finset.prod_sdiff hTsub] at hab
  change g 2 * ((∏ p ∈ X, g p) * ∏ p ∈ T.primeFactors, g p) = 2 at hab
  rw [← Finset.prod_filter_mul_prod_filter_not X
    (fun p => p ^ n.factorization p % 8 = 1)] at hab
  change g 2 * (((∏ p ∈ X1, g p) * ∏ p ∈ Xr, g p) * ∏ p ∈ T.primeFactors, g p) = 2 at hab
  rw [← Finset.prod_filter_mul_prod_filter_not Xr
    (fun p => p ^ n.factorization p = 3)] at hab
  change g 2 * (((∏ p ∈ X1, g p) * ((∏ p ∈ X0, g p) * ∏ p ∈ X3, g p)) *
    ∏ p ∈ T.primeFactors, g p) = 2 at hab
  have hE1 : ∏ p ∈ X1, g p = ∏ d ∈ D1, 2*(d:ℝ)/(2*(d:ℝ)-1) := by
    rw [Finset.prod_image inj1]
    apply Finset.prod_congr rfl
    intro p hp
    have hc : (2:ℝ) * (lab n p : ℝ) = (p:ℝ) ^ n.factorization p + 1 := by
      exact_mod_cast (e1 p hp).1
    have hx : (p:ℝ) ^ n.factorization p ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (ext p (mX1 p hp).1).1.ne_zero)
    simp only [g]
    rw [hc, add_sub_cancel_right]
    field_simp
  have hE3 : ∏ p ∈ X3, g p = ∏ d ∈ D3, 4*(d:ℝ)/(4*(d:ℝ)-1) := by
    rw [Finset.prod_image inj3]
    apply Finset.prod_congr rfl
    intro p hp
    have hc : (4:ℝ) * (lab4 n p : ℝ) = (p:ℝ) ^ n.factorization p + 1 := by
      exact_mod_cast (e3 p hp).1
    have hx : (p:ℝ) ^ n.factorization p ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (ext p (mX3 p hp).1).1.ne_zero)
    simp only [g]
    rw [hc, add_sub_cancel_right]
    field_simp
  have hE0 : ∏ p ∈ X0, g p ≤ 4/3 := by
    have hX0sub : X0 ⊆ {3} := by
      intro p hp
      obtain ⟨h1, h3⟩ := Finset.mem_filter.mp hp
      have hpX := (Finset.mem_filter.mp h1).1
      rw [Finset.mem_singleton]
      exact prime_pow_eq (ext p hpX).1 Nat.prime_three (ext p hpX).2.1
        (h3.trans (pow_one 3).symm)
    have hval : ∀ p ∈ X0, g p = 4/3 := by
      intro p hp
      have h3 : (p:ℝ) ^ n.factorization p = 3 := by
        exact_mod_cast (Finset.mem_filter.mp hp).2
      simp only [g]
      rw [h3]
      norm_num
    rw [Finset.prod_congr rfl hval, Finset.prod_const]
    have hc := Finset.card_le_card hX0sub
    rw [Finset.card_singleton] at hc
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h | h <;> rw [h] <;> norm_num
  have hI : ∏ p ∈ T.primeFactors, g p ≤
      ∏ r ∈ T.primeFactors, (1 + 1/(r:ℝ)^(T.factorization r)) := by
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro r hr
    have hle : T.factorization r ≤ n.factorization r :=
      ((Nat.factorization_le_iff_dvd hT0 hn0).mpr hTdvd) r
    have h1r : (1:ℝ) ≤ r := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hr).one_lt.le
    have := one_div_pow_le_one_div_pow_of_le h1r hle
    simp only [g]
    linarith
  -- separate the collided labels
  set D3' := D3.filter (fun d => d ∉ D1) with hD3'
  have hsplit3 : (∏ d ∈ D3, 4*(d:ℝ)/(4*(d:ℝ)-1)) =
      (∏ d ∈ C, 4*(d:ℝ)/(4*(d:ℝ)-1)) * ∏ d ∈ D3', 4*(d:ℝ)/(4*(d:ℝ)-1) :=
    (Finset.prod_filter_mul_prod_filter_not D3 (fun d => d ∈ D1) _).symm
  have hDunion : D = D1 ∪ D3' := by
    ext d
    simp only [hD, hD3', Finset.mem_union, Finset.mem_filter]
    tauto
  have hDdisj : Disjoint D1 D3' := by
    rw [Finset.disjoint_left]
    intro d h1 h3
    exact (Finset.mem_filter.mp h3).2 h1
  have hFD : (∏ d ∈ D, 2*(d:ℝ)/(2*(d:ℝ)-1)) = (∏ d ∈ D1, 2*(d:ℝ)/(2*(d:ℝ)-1)) *
      ∏ d ∈ D3', 2*(d:ℝ)/(2*(d:ℝ)-1) := by
    rw [hDunion, Finset.prod_union hDdisj]
  have D1big : ∀ d ∈ D1, 1 ≤ d := fun d hd => by
    have := dlarge d (Finset.mem_union_left _ hd); omega
  have D3'big : ∀ d ∈ D3', 1 ≤ d := fun d hd => by
    have := dlarge d (Finset.mem_union_right _ (Finset.mem_filter.mp hd).1); omega
  have hG3 : (∏ d ∈ D3', 4*(d:ℝ)/(4*(d:ℝ)-1)) ≤ ∏ d ∈ D3', 2*(d:ℝ)/(2*(d:ℝ)-1) := by
    apply Finset.prod_le_prod
    · intro d hd
      have : (1:ℝ) ≤ d := by exact_mod_cast D3'big d hd
      exact (div_pos (by linarith) (by linarith)).le
    · intro d hd
      exact shift4_le_shift2 d (by exact_mod_cast D3'big d hd)
  have hg2 : g 2 = 1 + 1/(2:ℝ)^a := by simp only [g, ha_def]; push_cast; ring
  rw [hE1, hE3, hsplit3, hg2] at hab
  -- abbreviations
  have hP1 := prodF_nonneg D1 D1big
  have hQ3 := prodF_nonneg D3' D3'big
  have hP3 := prodG_nonneg D3' D3'big
  have hPC := prodG_nonneg C (fun d hd => by have := Cbig d hd; omega)
  have hI0 : 0 ≤ ∏ p ∈ T.primeFactors, g p := Finset.prod_nonneg (fun _ _ => by positivity)
  have hE00 : 0 ≤ ∏ p ∈ X0, g p := Finset.prod_nonneg (fun _ _ => by positivity)
  have hcomp := hc1.trans hc2
  rw [hFD] at hcomp
  have hb0 : 0 ≤ 1 + 1/(2:ℝ)^a := by positivity
  have hexp : Real.exp (45 * H / 22) = Real.exp (3 * H / 2) * Real.exp (6 * H / 11) := by
    rw [← Real.exp_add]; ring_nf
  generalize ∏ d ∈ D1, 2*(d:ℝ)/(2*(d:ℝ)-1) = P1 at hab hcomp hP1
  generalize ∏ d ∈ D3', 2*(d:ℝ)/(2*(d:ℝ)-1) = Q3 at hab hcomp hQ3 hG3
  generalize ∏ d ∈ D3', 4*(d:ℝ)/(4*(d:ℝ)-1) = P3 at hab hP3 hG3
  generalize ∏ d ∈ C, 4*(d:ℝ)/(4*(d:ℝ)-1) = PC at hab hPC Cprod
  generalize ∏ p ∈ T.primeFactors, g p = I at hab hI hI0
  generalize ∏ r ∈ T.primeFactors, (1 + 1/(r:ℝ)^(T.factorization r)) = IT at hI hcomp
  generalize ∏ p ∈ X0, g p = E0 at hab hE0 hE00
  generalize 1 + 1/(2:ℝ)^a = b at hab hb0 ⊢
  rw [hexp]
  have hIT0 : 0 ≤ IT := hI0.trans hI
  have step1 : P1 * P3 * I ≤ P1 * Q3 * IT :=
    mul_le_mul (mul_le_mul_of_nonneg_left hG3 hP1) hI hI0 (mul_nonneg hP1 hQ3)
  have step2 : E0 * (P1 * P3 * I) ≤ (4/3) * Real.exp (3 * H / 2) :=
    mul_le_mul hE0 (step1.trans (by linarith [hcomp, show IT * (P1 * Q3) = P1 * Q3 * IT by ring]))
      (by positivity) (by norm_num)
  have step3 : E0 * (P1 * P3 * I) * PC ≤ (4/3) * Real.exp (3 * H / 2) * Real.exp (6 * H / 11) :=
    mul_le_mul step2 Cprod hPC (by positivity)
  calc (2:ℝ) = b * (E0 * (P1 * P3 * I) * PC) := by rw [← hab]; ring
    _ ≤ b * ((4/3) * Real.exp (3 * H / 2) * Real.exp (6 * H / 11)) :=
        mul_le_mul_of_nonneg_left step3 hb0
    _ = _ := by ring

/-- Every unitary perfect number is even (proved here from the definition,
independently of the stubbed upstream `even_of_isUnitaryPerfect`). -/
theorem factorization_two_pos {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < n.factorization 2 := by
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  by_contra h0
  have h0' : n.factorization 2 = 0 := by omega
  have hnot2 : ¬ 2 ∣ n := fun h =>
    absurd (Nat.prime_two.factorization_pos_of_dvd hn0 h) (by omega)
  have hf := prod_formula hn
  have hpow : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hf, ← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by rintro rfl; exact hnot2 (Nat.dvd_of_mem_primeFactors hp)
    have hodd : Odd p := hpp.odd_of_ne_two hp2
    have : Odd (p ^ n.factorization p) := hodd.pow
    rw [← even_iff_two_dvd, add_comm]
    exact this.add_one
  have hcard : n.primeFactors.card ≤ 1 := by
    by_contra hc
    replace hc : 2 ≤ n.primeFactors.card := by omega
    have h4 : 2 ^ 2 ∣ 2 * n := (Nat.pow_dvd_pow 2 hc).trans hpow
    have : 2 ∣ n := by
      rw [show 2 ^ 2 = 2 * 2 by norm_num] at h4
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h4
    exact hnot2 this
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc | hc
  · have hemp := Finset.card_eq_zero.mp hc
    rw [hemp, Finset.prod_empty] at hf
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
    have hself := prod_pow_self hn0
    rw [hp, Finset.prod_singleton] at hf hself
    rw [hself] at hf
    have hn1 : n = 1 := by omega
    rw [hn1] at hp
    simp at hp

/-- Odd binary exponent: `H ≥ (22/45) log(3/(2(1+2^{-a})))`. Tight at `n = 6`. -/
theorem upn_reciprocal_log_bound_odd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (n.factorization 2)) :
    (22/45:ℝ) * Real.log (3 / (2 * (1 + 1/(2:ℝ)^(n.factorization 2)))) ≤
      ∑ r ∈ (n / (2 ^ n.factorization 2 * (2 ^ n.factorization 2 + 1))).primeFactors,
        1/(r:ℝ) := by
  have ha0 : 0 < n.factorization 2 := ha.pos
  set H := ∑ r ∈ (n / (2 ^ n.factorization 2 * (2 ^ n.factorization 2 + 1))).primeFactors,
    1/(r:ℝ)
  set b := 1 + 1/(2:ℝ)^(n.factorization 2) with hb
  have hb1 : (1:ℝ) ≤ b := by
    have : (0:ℝ) ≤ 1/(2:ℝ)^(n.factorization 2) := by positivity
    linarith
  have hq : 0 < 3 / (2 * b) := by positivity
  by_cases hH : H ≤ 1/2
  · have h := upn_compression_core_odd hn rfl ha (upn_decomp hn ha0) hH
    have hle : 3 / (2 * b) ≤ Real.exp (45 * H / 22) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.exp_pos (45 * H / 22)]
    have hl := Real.log_le_log hq hle
    rw [Real.log_exp] at hl
    linarith
  · have hl := Real.log_le_sub_one_of_pos hq
    have h32 : 3 / (2 * b) ≤ 3 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith

/-- PARITY-FREE BOUND. Every unitary perfect number `n`, with `a = v₂(n)` and
`T = n / (2^a (2^a+1))`, satisfies `H ≥ (22/45) log(3/(2(1+2^{-a})))`. No
hypothesis on `a`; for even `a` the stronger `upn_reciprocal_log_bound` holds. -/
theorem upn_reciprocal_log_bound_all {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (22/45:ℝ) * Real.log (3 / (2 * (1 + 1/(2:ℝ)^(n.factorization 2)))) ≤
      ∑ r ∈ (n / (2 ^ n.factorization 2 * (2 ^ n.factorization 2 + 1))).primeFactors,
        1/(r:ℝ) := by
  rcases Nat.even_or_odd (n.factorization 2) with he | ho
  · have ha0 := factorization_two_pos hn
    have h := upn_reciprocal_log_bound hn he ha0
    set H := ∑ r ∈ (n / (2 ^ n.factorization 2 * (2 ^ n.factorization 2 + 1))).primeFactors,
      1/(r:ℝ)
    set b := 1 + 1/(2:ℝ)^(n.factorization 2)
    have hb1 : (1:ℝ) ≤ b := by
      have : (0:ℝ) ≤ 1/(2:ℝ)^(n.factorization 2) := by positivity
      linarith
    have hb2 : b ≤ 3/2 := by
      have : (2:ℝ) ≤ 2^(n.factorization 2) := by
        calc (2:ℝ) = 2^1 := by norm_num
          _ ≤ 2^(n.factorization 2) := pow_le_pow_right₀ (by norm_num) ha0
      have : 1/(2:ℝ)^(n.factorization 2) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) this
      linarith
    have hH0 : 0 ≤ H := Finset.sum_nonneg (fun _ _ => by positivity)
    have hL1 : 0 ≤ Real.log (3 / (2 * b)) :=
      Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
    have hL12 : Real.log (3 / (2 * b)) ≤ Real.log (2 / b) :=
      Real.log_le_log (by positivity) (by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
    nlinarith
  · exact upn_reciprocal_log_bound_odd hn ho

lemma log_four_thirds : (2864/10000:ℝ) < Real.log (4/3:ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1/7:ℝ)) (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- Odd `a = v₂(n) ≥ 3`: `H > 7/50`. -/
theorem upn_reciprocal_gt_odd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (n.factorization 2)) (ha3 : 3 ≤ n.factorization 2) :
    (7/50:ℝ) <
      ∑ r ∈ (n / (2 ^ n.factorization 2 * (2 ^ n.factorization 2 + 1))).primeFactors,
        1/(r:ℝ) := by
  have h := upn_reciprocal_log_bound_odd hn ha
  have hp : 1/(2:ℝ)^(n.factorization 2) ≤ 1/2^3 :=
    one_div_pow_le_one_div_pow_of_le (by norm_num) ha3
  have hpos : (0:ℝ) < 1/(2:ℝ)^(n.factorization 2) := by positivity
  have hmono : Real.log (4/3:ℝ) ≤ Real.log (3 / (2 * (1 + 1/(2:ℝ)^(n.factorization 2)))) :=
    Real.log_le_log (by norm_num) (by
      rw [le_div_iff₀ (by positivity)]
      norm_num at hp ⊢
      nlinarith)
  have := log_four_thirds
  linarith

end Erdos1052Compression.UPN

#print axioms Erdos1052Compression.log_lower
#print axioms Erdos1052Compression.log_upper
#print axioms Erdos1052Compression.repeated_component_loss
#print axioms Erdos1052Compression.compressed_prime_log
#print axioms Erdos1052Compression.compression_margin
#print axioms Erdos1052Compression.composite_shift_log
#print axioms Erdos1052Compression.compression_from_log_estimates
#print axioms Erdos1052Compression.log_boundary
#print axioms Erdos1052Compression.reciprocal_bound_from_compression
#print axioms Erdos1052Compression.base_minfac_injective
#print axioms Erdos1052Compression.sum_le_cover
#print axioms Erdos1052Compression.proper_divisor_row
#print axioms Erdos1052Compression.divisor_row
#print axioms Erdos1052Compression.divisor_sum_le_two
#print axioms Erdos1052Compression.shift_log_nonneg
#print axioms Erdos1052Compression.shift_log_antitone
#print axioms Erdos1052Compression.exterior_log_budget
#print axioms Erdos1052Compression.residual_term
#print axioms Erdos1052Compression.residual_log_budget
#print axioms Erdos1052Compression.prod_eq_exp_sum_log
#print axioms Erdos1052Compression.compression_log
#print axioms Erdos1052Compression.compressed_sum_le
#print axioms Erdos1052Compression.abstract_compression
#print axioms Erdos1052Compression.oddPrimes_of_odd
#print axioms Erdos1052Compression.UPN.mem_udiv
#print axioms Erdos1052Compression.UPN.self_mem_udiv
#print axioms Erdos1052Compression.UPN.proper_eq_erase
#print axioms Erdos1052Compression.UPN.sum_udiv_eq_sum_proper_add
#print axioms Erdos1052Compression.UPN.sum_udiv_of_isUnitaryPerfect
#print axioms Erdos1052Compression.UPN.factorization_of_mem_udiv
#print axioms Erdos1052Compression.UPN.ppart_ne_zero
#print axioms Erdos1052Compression.UPN.factorization_ppart
#print axioms Erdos1052Compression.UPN.primeFactors_ppart
#print axioms Erdos1052Compression.UPN.ppart_mem_udiv
#print axioms Erdos1052Compression.UPN.eq_ppart_of_mem_udiv
#print axioms Erdos1052Compression.UPN.sum_udiv_eq_prod
#print axioms Erdos1052Compression.UPN.prod_formula
#print axioms Erdos1052Compression.UPN.prod_pow_self
#print axioms Erdos1052Compression.UPN.binary_block_dvd
#print axioms Erdos1052Compression.UPN.mod_four_of_dvd
#print axioms Erdos1052Compression.UPN.abund_identity
#print axioms Erdos1052Compression.UPN.upn_compression_core
#print axioms Erdos1052Compression.UPN.upn_decomp
#print axioms Erdos1052Compression.UPN.upn_reciprocal_log_bound
#print axioms Erdos1052Compression.UPN.upn_reciprocal_gt
#print axioms Erdos1052Compression.UPN.prime_pow_eq
#print axioms Erdos1052Compression.UPN.mod_eight_of_dvd
#print axioms Erdos1052Compression.UPN.pow_mod_eight
#print axioms Erdos1052Compression.UPN.shift4_log
#print axioms Erdos1052Compression.UPN.shift4_le_shift2
#print axioms Erdos1052Compression.UPN.upn_setup
#print axioms Erdos1052Compression.UPN.prodF_nonneg
#print axioms Erdos1052Compression.UPN.prodG_nonneg
#print axioms Erdos1052Compression.UPN.upn_compression_core_odd
#print axioms Erdos1052Compression.UPN.factorization_two_pos
#print axioms Erdos1052Compression.UPN.upn_reciprocal_log_bound_odd
#print axioms Erdos1052Compression.UPN.upn_reciprocal_log_bound_all
#print axioms Erdos1052Compression.UPN.log_four_thirds
#print axioms Erdos1052Compression.UPN.upn_reciprocal_gt_odd
