import Conjectures.Goldbach.LinnikElevenAllRangeReduction
import Conjectures.Goldbach.LinnikElevenBinaryBridge
import Conjectures.Goldbach.LinnikElevenHighRangeGrh

theorem Conjectures.Goldbach.LinnikElevenAllEvenGrh :
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → (∀ n : ℕ, 4 ≤ n → n ≤ 4 * 10 ^ 18 → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) → ∀ N : ℕ, 26 ≤ N → Even N → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 11 → ℕ, N = p + q + ∑ i : Fin 11, 2 ^ (a i + 1)) :=
  Conjectures.Goldbach.LinnikElevenAllRangeReduction
    Conjectures.Goldbach.LinnikElevenBinaryBridge
    Conjectures.Goldbach.LinnikElevenHighRangeGrh
