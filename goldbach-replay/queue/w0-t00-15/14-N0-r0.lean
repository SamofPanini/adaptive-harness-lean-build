import Mathlib
import ResearchSupport.Defs

open scoped BigOperators

theorem Conjectures.Goldbach.LinnikElevenHighRangeReduction :
    (∀ (N : ℕ) (c : ℕ → ℝ),
      (2 ^ 12 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N →
      ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
        ∃ a : Fin 11 → ℕ, N = p + q + ∑ i : Fin 11, 2 ^ (a i + 1)) →
      let L : ℕ := Nat.log 2 (101 * N / 800)
      let Le : ℝ := ((L - 2 : ℕ) : ℝ)
      let wf : ℕ → ℝ := fun m =>
        if m = 1 ∨ m = L then 1 / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1
      let th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0
      let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2
      let cnt : ℕ → ℝ := fun M =>
        ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n)
      let W : ℝ := ∑ j ∈ Finset.Icc 2 11, c j * ∑ m : (Fin j → Fin L),
        (∏ i, wf ((m i : ℕ) + 1) / Le) *
          (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then
            cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0)
      let bad : ℕ → ℕ := fun j =>
        ((Finset.univ : Finset (Fin j → Fin 4)).filter
          (fun f => ∑ i, 2 ^ (f i : ℕ) < 11)).card
      let U : ℝ := ∑ j ∈ Finset.Ico 2 11,
        |c j| * (bad j : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ j
      |W| ≤ U) →
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ N : ℕ, (2 ^ 12 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N →
      ∃ c : ℕ → ℝ,
        (let L : ℕ := Nat.log 2 (101 * N / 800)
         let Le : ℝ := ((L - 2 : ℕ) : ℝ)
         let wf : ℕ → ℝ := fun m =>
           if m = 1 ∨ m = L then 1 / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1
         let th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0
         let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2
         let cnt : ℕ → ℝ := fun M =>
           ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n)
         let W : ℝ := ∑ j ∈ Finset.Icc 2 11, c j * ∑ m : (Fin j → Fin L),
           (∏ i, wf ((m i : ℕ) + 1) / Le) *
             (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then
               cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0)
         let bad : ℕ → ℕ := fun j =>
           ((Finset.univ : Finset (Fin j → Fin 4)).filter
             (fun f => ∑ i, 2 ^ (f i : ℕ) < 11)).card
         let U : ℝ := ∑ j ∈ Finset.Ico 2 11,
           |c j| * (bad j : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ j
         U < W)) →
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ N : ℕ, (2 ^ 12 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N →
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
        ∃ a : Fin 11 → ℕ, N = p + q + ∑ i : Fin 11, 2 ^ (a i + 1))) := by
  intro hbound hstrict hgrh N hN hEven
  apply Classical.byContradiction
  intro hNoRepresentation
  obtain ⟨c, hc⟩ := hstrict hgrh N hN hEven
  have hb := hbound N c hN hNoRepresentation
  dsimp only at hb hc
  exact (not_lt_of_ge (le_trans (le_abs_self _) hb)) hc
