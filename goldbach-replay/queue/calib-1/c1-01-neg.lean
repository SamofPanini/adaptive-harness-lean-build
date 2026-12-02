import Conjectures.Cuts.Taska123c32f5187ee3c1b326881
import Conjectures.Cuts.Task905e59908c9f54d37df87e29
import Conjectures.Cuts.Taskbffb98889c11e8449d94730c
import Conjectures.Cuts.Task337d615f8aa953b0dd273b3b

/-! The parity reduction is adapted from yff12581, goldbach-proofs commit
ecc5013fdb94ed34fb9cb6d7a0f2531885283769 (Apache-2.0). -/

private theorem odd_small :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (52 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (10 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 := by
  intro q a x hq₁ hq₂ hodd
  by_cases hp : q.Prime
  · exact Conjectures.Cuts.Task905e59908c9f54d37df87e29 q a x hq₁ hq₂ hodd hp
  · exact Conjectures.Cuts.Taskbffb98889c11e8449d94730c q a x hq₁ hq₂ hodd hp


private theorem even_layer : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → ¬(4 : ℕ) ∣ x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (10 : ℕ) → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3 := by
  have h₁ := Conjectures.Cuts.Task337d615f8aa953b0dd273b3b
  have h₂ := odd_small
  intro q a x h3 h105 heven h4 haq hcop hx1 hx2
  obtain ⟨m, rfl⟩ : ∃ m, q = 2 * m := by
    obtain ⟨k, hk⟩ := heven
    exact ⟨k, by omega⟩
  have hmodd : Odd m := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | h
    · exact absurd ⟨k, by omega⟩ h4
    · exact h
  have hm3 : 3 ≤ m := by
    obtain ⟨k, hk⟩ := hmodd
    omega
  have hm52 : m ≤ 52 := by omega
  have haodd : Odd a := by
    rcases Nat.even_or_odd a with ⟨k, hk⟩ | h
    · exfalso
      have h2 : 2 ∣ Nat.gcd a (2 * m) := Nat.dvd_gcd ⟨k, by omega⟩ ⟨m, rfl⟩
      rw [hcop] at h2
      omega
    · exact h
  have hcopm : (a % m).Coprime m := by
    have ham : a.Coprime m := Nat.Coprime.coprime_mul_left_right hcop
    unfold Nat.Coprime at ham ⊢
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact ham
  have hlt : a % m < m := Nat.mod_lt _ (by omega)
  have hB := h₂ m (a % m) x hm3 hm52 hmodd hlt hcopm hx1 hx2
  rw [Nat.mod_mod] at hB
  have hA := h₁ m a x hmodd haodd
  have htot : (2 * m).totient = m.totient := by
    rw [Nat.totient_mul (Nat.coprime_two_left.mpr hmodd), Nat.totient_two, one_mul]
  rw [htot]
  have key := abs_sub_le (∑ x12 ∈ Finset.range (x + (1 : ℕ)) with x12 % (2 * m) = a % (2 * m), ArithmeticFunction.vonMangoldt x12) (∑ x12 ∈ Finset.range (x + (1 : ℕ)) with x12 % m = a % m, ArithmeticFunction.vonMangoldt x12) ((x : ℝ) / (m.totient : ℝ))
  linarith

theorem Conjectures.Cuts.Taskaed3b0d3a855f85f9952a558 : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (10 : ℕ) → (9000000000 : ℕ) < x3 → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3 := by
  intro q a x h3 h105 he hlt hcop hlo hhi h9
  by_cases h4 : 4 ∣ q
  · exact Conjectures.Cuts.Taska123c32f5187ee3c1b326881 q a x h3 h105 he h4 hlt hcop h9.le hhi
  · exact even_layer q a x h3 h105 he h4 hlt hcop hlo hhi
