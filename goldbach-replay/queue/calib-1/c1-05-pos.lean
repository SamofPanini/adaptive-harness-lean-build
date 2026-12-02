import Conjectures.Cuts.Taskd919199b287c202e8fb43263
import Conjectures.Cuts.Task5a10b8e4b80a2d6024199469
import Conjectures.Cuts.Task905e59908c9f54d37df87e29
import Conjectures.Cuts.Taskbffb98889c11e8449d94730c
import Conjectures.Cuts.Taskc1e9ee5bea81cca90ce3166c
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- All the numerical work is done in these modules of this repository and in the modules they name:
-- Conjectures.Cuts.Taskd919199b287c202e8fb43263 (haor,
-- commit 79cc209d223b97519870f19c426310fbf4f939dc).
-- Conjectures.Cuts.Task5a10b8e4b80a2d6024199469 (infinityedge01,
-- commit c6f40e8255a08862914be9eafb37f9247bc78200).
-- Conjectures.Cuts.Task905e59908c9f54d37df87e29 (chinazsdyxh,
-- commit 78886fe2fead2c7752effaf5c0975f45578417be).
-- Conjectures.Cuts.Taskbffb98889c11e8449d94730c (ntzhouhao-code,
-- commit d6f0f1129eedaa675aeb13e3d060ab594f7ddba7).
-- Conjectures.Cuts.Taskc1e9ee5bea81cca90ce3166c (condercx,
-- commit 7843e294ee2b75502ffe774234c56f780b706363).
-- New here: the passage from an odd modulus to its double and the union of the cases, and
-- the comparison of the square root bound with the logarithmic bound on this range.

namespace GoldbachTwiceOdd


/-- From an odd modulus to its double. -/
theorem double_modulus {m a n : ℕ} (hm2 : m % 2 = 1) (hm3 : 3 ≤ m) (hcop : a.Coprime (2 * m)) (hn : 1 ≤ n)
    (hmain : |∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % m = a % m), ArithmeticFunction.vonMangoldt k - (n : ℝ) / Nat.totient m|
        ≤ (4 : ℝ) * √(n : ℝ)) :
    |∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % (2 * m) = a % (2 * m)), ArithmeticFunction.vonMangoldt k - (n : ℝ) / Nat.totient (2 * m)|
        ≤ (4 : ℝ) * √(n : ℝ) + Real.log n := by
  classical
  have hodd : Odd m := Nat.odd_iff.mpr hm2
  have ha2 : a % 2 = 1 := by
    have h2 : a.Coprime 2 := Nat.Coprime.coprime_mul_right_right hcop
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · exfalso
      have : 2 ∣ Nat.gcd a 2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) dvd_rfl
      rw [h2] at this
      omega
    · exact h
  have htot : Nat.totient (2 * m) = Nat.totient m := by
    rw [Nat.totient_mul (by rw [Nat.coprime_two_left]; exact hodd), Nat.totient_two, one_mul]
  rw [htot]
  have hiff : ∀ k : ℕ, k % (2 * m) = a % (2 * m) ↔ (k % m = a % m ∧ k % 2 = 1) := by
    intro k
    have hc : Nat.Coprime 2 m := by rw [Nat.coprime_two_left]; exact hodd
    have h := Nat.modEq_and_modEq_iff_modEq_mul (a := k) (b := a) hc
    constructor
    · intro hk
      obtain ⟨h1, h2⟩ := h.mpr hk
      exact ⟨h2, by have : k % 2 = a % 2 := h1; omega⟩
    · rintro ⟨h1, h2⟩
      exact h.mp ⟨by show k % 2 = a % 2; omega, h1⟩
  set P := ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % m = a % m), ArithmeticFunction.vonMangoldt k with hP
  set Q := ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % (2 * m) = a % (2 * m)), ArithmeticFunction.vonMangoldt k with hQ
  set S := ((Finset.range (n + 1)).filter (fun k => k % m = a % m)).filter (fun k => ¬ k % 2 = 1) with hS
  have hsplit : P = Q + ∑ k ∈ S, ArithmeticFunction.vonMangoldt k := by
    rw [hP, ← Finset.sum_filter_add_sum_filter_not _ (fun k => k % 2 = 1), Finset.filter_filter]
    congr 1
    apply Finset.sum_congr _ fun _ _ => rfl
    ext k
    simp only [Finset.mem_filter, hiff]
  have hE0 : 0 ≤ ∑ k ∈ S, ArithmeticFunction.vonMangoldt k :=
    Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hE1 : ∑ k ∈ S, ArithmeticFunction.vonMangoldt k ≤ Real.log n := by
    set T := (Finset.Icc 1 (Nat.log 2 n)).image (fun j => 2 ^ j) with hT
    have hsub : ∑ k ∈ S, ArithmeticFunction.vonMangoldt k ≤ ∑ k ∈ T, ArithmeticFunction.vonMangoldt k := by
      rw [← Finset.sum_filter_ne_zero]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        obtain ⟨hkS, hne⟩ := Finset.mem_filter.mp hk
        obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hkS
        have hkn := Finset.mem_range.mp (Finset.mem_filter.mp hk1).1
        have hpp : IsPrimePow k := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne
        obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff k).mp hpp
        have h2d : 2 ∣ p ^ j := Nat.dvd_of_mod_eq_zero (by omega)
        have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h2d)).symm
        subst hp2
        exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj, Nat.le_log_of_pow_le (by decide) (by omega)⟩, rfl⟩
      · intro k _ _; exact ArithmeticFunction.vonMangoldt_nonneg
    have hTs : ∑ k ∈ T, ArithmeticFunction.vonMangoldt k ≤ (Nat.log 2 n : ℝ) * Real.log 2 := by
      rw [hT, Finset.sum_image (fun x _ y _ h => Nat.pow_right_injective le_rfl h)]
      calc _ = ∑ _j ∈ Finset.Icc 1 (Nat.log 2 n), Real.log 2 := by
            apply Finset.sum_congr rfl
            intro j hj
            have := (Finset.mem_Icc.mp hj).1
            rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega), ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
            norm_num
        _ ≤ _ := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    have hlog : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
      rw [← Real.log_pow]
      apply Real.log_le_log (by positivity)
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    linarith
  have h1 := abs_le.mp hmain
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, Real.sqrt_nonneg (n : ℝ)]

end GoldbachTwiceOdd

namespace GoldbachAllModuli

theorem odd_le (q a n : ℕ) (h3 : 3 ≤ q) (h105 : q ≤ 105) (hodd : Odd q) (ha : a < q) (hc : a.Coprime q) (hlo : 8000000000 ≤ n) (hhi : n ≤ 10 ^ 10) :
    |∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k - (n : ℝ) / Nat.totient q| ≤ (4 : ℝ) * √(n : ℝ) + Real.log n := by
  by_cases h9 : n ≤ 9000000000
  · exact Conjectures.Cuts.Taskd919199b287c202e8fb43263 q a n h3 h105 hodd ha hc hlo hhi h9
  · exact Conjectures.Cuts.Task5a10b8e4b80a2d6024199469 q a n h3 h105 hodd ha hc hlo hhi (by omega)

theorem even_le (q a n : ℕ) (hq3 : 3 ≤ q) (hq105 : q ≤ 105) (hev : Even q) (ha : a < q) (hcop : a.Coprime q) (hlo : 8000000000 ≤ n) (hhi : n ≤ 10 ^ 10) :
    |∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k - (n : ℝ) / Nat.totient q| ≤ (4 : ℝ) * √(n : ℝ) + Real.log n := by
  by_cases h4 : 4 ∣ q
  · exact Conjectures.Cuts.Taskc1e9ee5bea81cca90ce3166c q a n hq3 hq105 hev h4 ha hcop hlo hhi
  obtain ⟨m, rfl⟩ : ∃ m, q = 2 * m := ⟨q / 2, by obtain ⟨t, ht⟩ := hev; omega⟩
  have hm2 : m % 2 = 1 := by
    by_contra h
    exact h4 ⟨m / 2, by omega⟩
  have hodd : Odd m := Nat.odd_iff.mpr hm2
  have hcm : a.Coprime m := Nat.Coprime.coprime_mul_left_right hcop
  have hrc : (a % m).Coprime m := by
    unfold Nat.Coprime at hcm ⊢
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact hcm
  have hlt : a % m < m := Nat.mod_lt _ (by omega)
  have key : |∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % m = (a % m) % m), ArithmeticFunction.vonMangoldt k - (n : ℝ) / Nat.totient m|
      ≤ (4 : ℝ) * √(n : ℝ) := by
    by_cases hp : m.Prime
    · exact Conjectures.Cuts.Task905e59908c9f54d37df87e29 m (a % m) n (by omega) (by omega) hodd hp hlt hrc hlo
        hhi
    · exact Conjectures.Cuts.Taskbffb98889c11e8449d94730c m (a % m) n (by omega) (by omega) hodd hp hlt hrc hlo
        hhi
  rw [Nat.mod_mod] at key
  exact GoldbachTwiceOdd.double_modulus hm2 (by omega) hcop (by omega) key

theorem all_le (q a n : ℕ) (h3 : 3 ≤ q) (h105 : q ≤ 105) (ha : a < q) (hc : a.Coprime q) (hlo : 8000000000 ≤ n) (hhi : n ≤ 10 ^ 10) :
    |∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k - (n : ℝ) / Nat.totient q| ≤ (4 : ℝ) * √(n : ℝ) + Real.log n := by
  rcases Nat.even_or_odd q with he | hodd
  · exact even_le q a n h3 h105 he ha hc hlo hhi
  · exact odd_le q a n h3 h105 hodd ha hc hlo hhi

end GoldbachAllModuli

namespace GoldbachLogForm

/-- Between eight and ten billion the square root bound is below the logarithmic one. -/
theorem compare {x : ℝ} (h1 : 8000000000 ≤ x) (h2 : x ≤ 10000000000) :
    4 * √x + Real.log x ≤ x / (840 * Real.log x) := by
  have hx : 0 < x := by linarith
  have hl0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hl : Real.log x ≤ 24 := by
    rw [Real.log_le_iff_le_exp hx]
    have h3 : (2.7 : ℝ) ^ 24 ≤ Real.exp 1 ^ 24 := by
      gcongr
      linarith [Real.exp_one_gt_d9]
    have h4 : Real.exp 1 ^ 24 = Real.exp 24 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h4] at h3
    have h5 : (10000000000 : ℝ) ≤ 2.7 ^ 24 := by norm_num
    linarith
  have hs : 89442 ≤ √x := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hsq : √x * √x = x := Real.mul_self_sqrt hx.le
  rw [le_div_iff₀ (by positivity)]
  have h6 : (4 * √x + Real.log x) * (840 * Real.log x) ≤ (4 * √x + 24) * (840 * 24) := by
    gcongr
  nlinarith

end GoldbachLogForm

theorem Conjectures.Cuts.Task4ebebaabe61f88e59ca9776b : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (30 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10000000000 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro q a n h3 h105 _ ha hc hlo hhi
  have h := GoldbachAllModuli.all_le q a n h3 h105 ha hc hlo (hhi.trans (by norm_num))
  exact h.trans (GoldbachLogForm.compare (by exact_mod_cast hlo) (by exact_mod_cast hhi))
