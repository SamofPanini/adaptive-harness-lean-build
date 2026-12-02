import Mathlib
import ResearchSupport.Defs

open scoped BigOperators

private theorem linnikBridge_succ_le_pow (j : ℕ) :
    j + 1 ≤ (2 : ℕ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ]
      omega

private theorem linnikBridge_sum_powers (k m : ℕ)
    (hmin : k ≤ m) (hmax : m < (2 : ℕ) ^ k) :
    ∃ a : Fin k → ℕ, m = ∑ i : Fin k, 2 ^ (a i) := by
  induction k generalizing m with
  | zero =>
      rw [pow_zero] at hmax
      have hm : m = 0 := by omega
      exact ⟨fun i => Fin.elim0 i, by simp [hm]⟩
  | succ k ih =>
      have hpow : (2 : ℕ) ^ (k + 1) = (2 : ℕ) ^ k * 2 :=
        pow_succ _ _
      have hex : ∃ e : ℕ,
          k ≤ m - 2 ^ e ∧ m - 2 ^ e < (2 : ℕ) ^ k ∧ 2 ^ e ≤ m := by
        by_cases hlow : m ≤ (2 : ℕ) ^ k
        · refine ⟨0, ?_, ?_, ?_⟩ <;> rw [pow_zero] <;> omega
        · by_cases hhigh : (2 : ℕ) ^ k + k ≤ m
          · exact ⟨k, by omega, by omega, by omega⟩
          · cases k with
            | zero => omega
            | succ j =>
                have hj := linnikBridge_succ_le_pow j
                have hpow' : (2 : ℕ) ^ (j + 1) = (2 : ℕ) ^ j * 2 :=
                  pow_succ _ _
                exact ⟨j, by omega, by omega, by omega⟩
      obtain ⟨e, hlo, hhi, he⟩ := hex
      obtain ⟨a, ha⟩ := ih (m - 2 ^ e) hlo hhi
      refine ⟨Fin.cons e a, ?_⟩
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [← ha]
      omega

theorem Conjectures.Goldbach.LinnikShortIntervalBridge :
    ∀ (K : ℕ) (C X₀ X₁ : ℝ), 0 < C → 1 ≤ X₀ →
      (∀ X : ℝ, X₀ ≤ X → X ≤ X₁ → ∃ n : ℕ,
        X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + C * Real.log X ^ 2 ∧ Even n ∧
          ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) →
      ∀ N : ℕ, Even N →
        X₀ ≤ (N : ℝ) - (2 ^ (K + 1) - 2) →
        (N : ℝ) - (2 ^ (K + 1) - 2) ≤ X₁ →
        C * Real.log (N : ℝ) ^ 2 ≤ 2 ^ (K + 1) - 2 - 2 * (K : ℝ) →
        ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
          ∃ a : Fin K → ℕ, N = p + q + ∑ i : Fin K, 2 ^ (a i + 1) := by
  intro K C X₀ X₁ hC hX₀ hwindow N hN hstart hend hbudget
  let X : ℝ := (N : ℝ) - ((2 : ℝ) ^ (K + 1) - 2)
  have hXone : 1 ≤ X := le_trans hX₀ hstart
  have hK : (0 : ℝ) ≤ (K : ℝ) := by positivity
  have hlength_nonneg : 0 ≤ C * Real.log (N : ℝ) ^ 2 :=
    mul_nonneg hC.le (sq_nonneg _)
  have hXN : X ≤ (N : ℝ) := by
    dsimp only [X]
    linarith only [hK, hlength_nonneg, hbudget]
  have hlog_nonneg : 0 ≤ Real.log X := Real.log_nonneg hXone
  have hlog : Real.log X ≤ Real.log (N : ℝ) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one hXone) hXN
  have hsquare : Real.log X ^ 2 ≤ Real.log (N : ℝ) ^ 2 := by
    simpa only [pow_two] using
      (mul_le_mul hlog hlog hlog_nonneg (hlog_nonneg.trans hlog))
  have hlength := mul_le_mul_of_nonneg_left hsquare hC.le
  obtain ⟨n, hnlo, hnhi, hneven, p, q, hp, hq, hn⟩ :=
    hwindow X hstart hend
  have hgaplo : 2 * (K : ℝ) ≤ (N : ℝ) - (n : ℝ) := by
    dsimp only [X] at hnhi
    linarith only [hnhi, hlength, hbudget]
  have hgaphi : (N : ℝ) - (n : ℝ) ≤ (2 : ℝ) ^ (K + 1) - 2 := by
    dsimp only [X] at hnlo
    linarith only [hnlo]
  have hnN : n ≤ N := by
    exact_mod_cast (show (n : ℝ) ≤ (N : ℝ) by linarith only [hgaplo, hK])
  obtain ⟨u, hu⟩ := hN
  obtain ⟨v, hv⟩ := hneven
  let m : ℕ := u - v
  have hNm : N = n + 2 * m := by
    dsimp only [m]
    omega
  have hNm_real : (N : ℝ) = (n : ℝ) + 2 * (m : ℝ) := by
    exact_mod_cast hNm
  have hmlo_real : (K : ℝ) ≤ (m : ℝ) := by
    linarith only [hgaplo, hNm_real]
  have hmhi_real : (m : ℝ) < (2 : ℝ) ^ K := by
    rw [pow_succ] at hgaphi
    linarith only [hgaphi, hNm_real]
  have hmlo : K ≤ m := by exact_mod_cast hmlo_real
  have hmhi : m < (2 : ℕ) ^ K := by exact_mod_cast hmhi_real
  obtain ⟨a, ha⟩ := linnikBridge_sum_powers K m hmlo hmhi
  have hsum : (∑ i : Fin K, (2 : ℕ) ^ (a i + 1)) = 2 * m := by
    rw [ha, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ, Nat.mul_comm]
  refine ⟨p, q, hp, hq, a, ?_⟩
  calc
    N = n + 2 * m := hNm
    _ = p + q + ∑ i : Fin K, 2 ^ (a i + 1) := by rw [hn, hsum]
