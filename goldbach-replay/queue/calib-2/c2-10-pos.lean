import Conjectures.TwinPrimes.UnconditionalShort

open Finset OAI.LargePrimeGaps

theorem Conjectures.Goldbach.BvEndpointSplit :
    let E := fun (X q a : ℕ) => |∑ n ∈ (Finset.Icc 1 X).filter (fun n => Nat.mod n q = Nat.mod a q), (ArithmeticFunction.vonMangoldt : ℕ → ℝ) n - (X : ℝ) / (q.totient : ℝ)|
    (∀ A : ℝ, 0 < A → ∀ b : ℝ, 0 < b → ∃ B : ℕ → ℝ, ∃ X0 : ℕ, ∀ X ≥ X0,
      (∀ q ∈ Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (-b)⌋₊ + 1) ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊, ∀ a, Nat.Coprime a q → E X q a ≤ B q) ∧
      ∑ q ∈ Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (-b)⌋₊ + 1) ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊, B q ≤ (X : ℝ) / Real.log (X : ℝ) ^ A) →
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, ∀ X : ℕ, (X : ℝ) ≥ X0 →
      ∃ B : ℕ → ℝ, (∀ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊, ∀ a, Nat.Coprime a q → E X q a ≤ B q) ∧
      ∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊, B q ≤ C * (X : ℝ) / Real.log (X : ℝ) ^ A := by
  intro E hTop A hA
  obtain ⟨b, hb, M, hM, x₀, _, hSmall⟩ := roughFifthBV A hA
  obtain ⟨Bt, T, hTopBound⟩ := hTop A hA b hb
  refine ⟨M + 1, by positivity, max x₀ (max (T : ℝ) (Real.exp 1)), ?_⟩
  intro X hX
  obtain ⟨hx₀, hRest⟩ := max_le_iff.mp hX
  obtain ⟨hT, hExp⟩ := max_le_iff.mp hRest
  have hTX : T ≤ X := by exact_mod_cast hT
  have hLog : 1 ≤ Real.log (X : ℝ) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hExp)).2 hExp
  let low := ⌊(X : ℝ) ^ (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (-b)⌋₊
  let high := ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊
  have hLowHigh : low ≤ high := by
    apply Nat.floor_mono
    exact mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg X) _)
      (Real.rpow_le_one_of_one_le_of_nonpos hLog (neg_nonpos.mpr hb.le))
  obtain ⟨hTopClass, hTopSum⟩ := hTopBound X hTX
  have hSmallSum : ∑ q ∈ Icc 1 low, (endpointError X q : ℝ) ≤
      M * (X : ℝ) / Real.log (X : ℝ) ^ A := by
    simpa only [low, Real.rpow_neg (zero_le_one.trans hLog), div_eq_mul_inv] using
      hSmall (X : ℝ) hx₀
  let B : ℕ → ℝ := fun q => if q ≤ low then (endpointError X q : ℝ) else Bt q
  refine ⟨B, ?_, ?_⟩
  · intro q hq a ha
    obtain ⟨hqPos, hqHigh⟩ := mem_Icc.mp hq
    by_cases hqLow : q ≤ low
    · have hcop : (Nat.mod a q).Coprime q :=
        (Nat.gcd_rec q a).symm.trans ((Nat.gcd_comm q a).trans ha)
      have hPrefix : Ioc 0 X = Icc 1 X := by
        ext n
        simp only [mem_Ioc, mem_Icc]
        omega
      have hError := endpointClassError_le X (Nat.mod_lt a hqPos) hcop
      rw [residuePrefix, residueSlice, hPrefix] at hError
      simp only [E, B, ite_eq_left hqLow]
      exact hError
    · have hqTop : q ∈ Icc (low + 1) high :=
        mem_Icc.mpr ⟨by omega, hqHigh⟩
      simpa only [B, ite_eq_right hqLow] using hTopClass q hqTop a ha
  · have hPartition : Icc 1 high = Icc 1 low ∪ Icc (low + 1) high := by
      ext q
      simp only [mem_union, mem_Icc]
      omega
    have hDisjoint : Disjoint (Icc 1 low) (Icc (low + 1) high) := by
      rw [Finset.disjoint_left]
      intro q hq hq'
      have h₁ := (mem_Icc.mp hq).2
      have h₂ := (mem_Icc.mp hq').1
      omega
    change ∑ q ∈ Icc 1 high, B q ≤ (M + 1) * (X : ℝ) / Real.log (X : ℝ) ^ A
    rw [hPartition, sum_union hDisjoint]
    calc
      _ = (∑ q ∈ Icc 1 low, (endpointError X q : ℝ)) + ∑ q ∈ Icc (low + 1) high, Bt q := by
        congr 1
        · apply sum_congr rfl
          intro q hq
          exact ite_eq_left (mem_Icc.mp hq).2
        · apply sum_congr rfl
          intro q hq
          have hq' := (mem_Icc.mp hq).1
          exact ite_eq_right (show ¬ q ≤ low by omega)
      _ ≤ M * (X : ℝ) / Real.log (X : ℝ) ^ A + (X : ℝ) / Real.log (X : ℝ) ^ A := by
        exact add_le_add hSmallSum hTopSum
      _ = _ := by rw [add_mul, add_div, one_mul]
