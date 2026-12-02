import Mathlib
import Conjectures.Cuts.Taskd919199b287c202e8fb43263
import Conjectures.Cuts.Taskc1e9ee5bea81cca90ce3166c
import Conjectures.Cuts.Task905e59908c9f54d37df87e29
import Conjectures.Cuts.Taskbffb98889c11e8449d94730c
import Conjectures.Cuts.Taskb9e59b890a81c0fc47965809

theorem Conjectures.Cuts.Task09d6deb0cd8ac6095c15f4bf : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (9000000000 : ℕ) → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3 := by
  intro x1 x2 x3 h1 h2 h3 h4 h5 h6
  rcases Nat.even_or_odd x1 with heven | hodd
  · rcases heven with ⟨k, hk⟩
    have hx1 : x1 = 2 * k := by omega
    have heven' : Even x1 := ⟨k, hk⟩
    by_cases h4d : (4 : ℕ) ∣ x1
    · exact Conjectures.Cuts.Taskc1e9ee5bea81cca90ce3166c x1 x2 x3 h1 h2 heven' h4d h3 h4 h5 (by omega)
    · have hoddk : Odd k := by
        rcases Nat.even_or_odd k with hek | hok
        · exfalso
          rcases hek with ⟨j, hj⟩
          exact h4d ⟨j, by omega⟩
        · exact hok
      have h4' : Nat.Coprime x2 (2 * k) := by rw [← hx1]; exact h4
      have hk2 : 2 ≤ k := by omega
      have hkne : k ≠ 2 := by rintro rfl; exact h4d ⟨1, by omega⟩
      have h3k : 3 ≤ k := by omega
      have h52k : k ≤ 52 := by omega
      have h0k : 0 < k := by omega
      have hc4 : Nat.Coprime x2 k := h4'.coprime_dvd_right ⟨2, by ring⟩
      have hcopk : Nat.Coprime (x2 % k) k := by
        have h1' : Nat.gcd (x2 % k) k = Nat.gcd k x2 := by rw [Nat.gcd_rec k x2]
        have h2' : Nat.gcd k x2 = 1 := by
          rw [Nat.gcd_comm]
          exact hc4
        exact h1'.trans h2'
      have hlt : x2 % k < k := Nat.mod_lt x2 h0k
      have hbridge := Conjectures.Cuts.Taskb9e59b890a81c0fc47965809 k x2 x3 hoddk h4'
      have hK : |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % k = x2 % k, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑k.totient| ≤ (4 : ℝ) * √↑x3 := by
        by_cases hp : Nat.Prime k
        · simpa [Nat.mod_mod] using Conjectures.Cuts.Task905e59908c9f54d37df87e29 k (x2 % k) x3 h3k h52k hoddk hp hlt hcopk h5 (by omega)
        · simpa [Nat.mod_mod] using Conjectures.Cuts.Taskbffb98889c11e8449d94730c k (x2 % k) x3 h3k h52k hoddk hp hlt hcopk h5 (by omega)
      rw [hx1, Nat.totient_two_mul_of_odd hoddk]
      have hcalc : |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % (2 * k) = x2 % (2 * k), ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑k.totient| ≤ |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % (2 * k) = x2 % (2 * k), ArithmeticFunction.vonMangoldt x10 - ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % k = x2 % k, ArithmeticFunction.vonMangoldt x10| + |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % k = x2 % k, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑k.totient| :=
        abs_sub_le _ _ _
      linarith [hbridge, hK, hcalc]
  · exact Conjectures.Cuts.Taskd919199b287c202e8fb43263 x1 x2 x3 h1 h2 hodd h3 h4 h5 (by omega) h6
