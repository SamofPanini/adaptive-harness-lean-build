import Mathlib
import ResearchSupport.Defs

open scoped BigOperators

private theorem goldbach_succ_le_pow_two (j : ℕ) : j + 1 ≤ (2 : ℕ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ]
      omega

private theorem goldbach_sum_powers (k m : ℕ) (hl : k ≤ m)
    (hu : m < (2 : ℕ) ^ k) :
    ∃ a : Fin k → ℕ, m = ∑ i : Fin k, (2 : ℕ) ^ a i := by
  induction k generalizing m with
  | zero =>
      have hm : m < 1 := by simpa only [pow_zero] using hu
      exact ⟨Fin.elim0, by simp; omega⟩
  | succ k ih =>
      have step (j : ℕ) (hle : (2 : ℕ) ^ j ≤ m)
          (hlo : k ≤ m - (2 : ℕ) ^ j)
          (hhi : m - (2 : ℕ) ^ j < (2 : ℕ) ^ k) :
          ∃ a : Fin (k + 1) → ℕ, m = ∑ i : Fin (k + 1), (2 : ℕ) ^ a i := by
        obtain ⟨a, ha⟩ := ih _ hlo hhi
        refine ⟨Fin.cons j a, ?_⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      by_cases hsmall : m ≤ (2 : ℕ) ^ k
      · apply step 0 <;> simp only [pow_zero] <;> omega
      · rw [pow_succ] at hu
        by_cases hlarge : (2 : ℕ) ^ k + k ≤ m
        · exact step k (by omega) (by omega) (by omega)
        · cases k with
          | zero =>
              norm_num at hsmall hu <;> omega
          | succ j =>
              rw [pow_succ (2 : ℕ) j] at hsmall hlarge hu
              have hj := goldbach_succ_le_pow_two j
              refine step j (by omega) (by omega) ?_
              rw [pow_succ]
              omega

theorem Conjectures.Goldbach.LinnikShortIntervalBridge :
    ∀ (K : ℕ) (C X₀ X₁ : ℝ), 0 < C → 1 ≤ X₀ → (∀ X : ℝ, X₀ ≤ X → X ≤ X₁ → ∃ n : ℕ, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + C * Real.log X ^ 2 ∧ Even n ∧ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) → ∀ N : ℕ, Even N → X₀ ≤ (N : ℝ) - (2 ^ (K + 1) - 2) → (N : ℝ) - (2 ^ (K + 1) - 2) ≤ X₁ → C * Real.log (N : ℝ) ^ 2 ≤ 2 ^ (K + 1) - 2 - 2 * (K : ℝ) → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin K → ℕ, N = p + q + ∑ i : Fin K, 2 ^ (a i + 1) := by
  intro K C X₀ X₁ hC hX₀ hinter N hNe hXlo hXhi hlim
  let W : ℝ := (2 : ℝ) ^ (K + 1) - 2
  let X : ℝ := (N : ℝ) - W
  have hlim' : C * Real.log (N : ℝ) ^ 2 ≤ W - 2 * (K : ℝ) := hlim
  have hW : 0 ≤ W := by
    have hprod : 0 ≤ C * Real.log (N : ℝ) ^ 2 :=
      mul_nonneg hC.le (sq_nonneg _)
    have hK : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
    linarith only [hlim', hprod, hK]
  have hX1 : 1 ≤ X := le_trans hX₀ hXlo
  have hXN : X ≤ (N : ℝ) := sub_le_self _ hW
  have hlog := Real.log_le_log (show 0 < X by linarith only [hX1]) hXN
  have hlog0 := Real.log_nonneg hX1
  have hdiff : 0 ≤
      (Real.log (N : ℝ) - Real.log X) * (Real.log (N : ℝ) + Real.log X) :=
    mul_nonneg (sub_nonneg.mpr hlog) (by linarith only [hlog, hlog0])
  have hsq : Real.log X ^ 2 ≤ Real.log (N : ℝ) ^ 2 := by
    nlinarith only [hdiff]
  have hwidth := mul_le_mul_of_nonneg_left hsq hC.le
  obtain ⟨n, hnlo, hnhi, hne, p, q, hp, hq, hn⟩ := hinter X hXlo hXhi
  have hn_le : (n : ℝ) + 2 * (K : ℝ) ≤ (N : ℝ) := by
    change (n : ℝ) ≤ (N : ℝ) - W + C * Real.log X ^ 2 at hnhi
    linarith only [hnhi, hwidth, hlim']
  have hN_le : (N : ℝ) + 2 ≤ (n : ℝ) + (2 : ℝ) ^ (K + 1) := by
    change (N : ℝ) - ((2 : ℝ) ^ (K + 1) - 2) ≤ (n : ℝ) at hnlo
    linarith only [hnlo]
  have hlo : n + 2 * K ≤ N := by exact_mod_cast hn_le
  have hhi : N + 2 ≤ n + (2 : ℕ) ^ (K + 1) := by exact_mod_cast hN_le
  obtain ⟨u, hu⟩ := hNe
  obtain ⟨v, hv⟩ := hne
  let m : ℕ := u - v
  have hmlo : K ≤ m := by
    dsimp [m]
    omega
  have hmhi : m < (2 : ℕ) ^ K := by
    rw [pow_succ] at hhi
    dsimp [m]
    omega
  have hsplit : N = n + m * 2 := by
    dsimp [m]
    omega
  obtain ⟨a, ha⟩ := goldbach_sum_powers K m hmlo hmhi
  have hs : (∑ i : Fin K, (2 : ℕ) ^ (a i + 1)) =
      (∑ i : Fin K, (2 : ℕ) ^ a i) * 2 := by
    simp only [pow_succ, Finset.sum_mul]
  refine ⟨p, q, hp, hq, a, ?_⟩
  rw [hs, ← ha, ← hn]
  exact hsplit
