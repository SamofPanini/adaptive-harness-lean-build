import Conjectures.Cuts.Taskd919199b287c202e8fb43263
import Conjectures.Cuts.Task5a10b8e4b80a2d6024199469
import Conjectures.Cuts.Taskc1e9ee5bea81cca90ce3166c
import Conjectures.Cuts.Task905e59908c9f54d37df87e29
import Conjectures.Cuts.Taskbffb98889c11e8449d94730c
import Conjectures.Cuts.Task337d615f8aa953b0dd273b3b

/- The parity reduction is adapted from yff12581, goldbach-proofs commit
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

private theorem windowBudget {n : ℕ} (lo : 8000000000 ≤ n) (hi : n ≤ 10000000000) :
    4 * Real.sqrt n + Real.log n ≤ (n : ℝ) / (840 * Real.log n) := by
  have npos : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have logpos := Real.log_pos npos
  have logcap := GoldbachOddComp.log_upper (n := n) (by omega)
    (hi.trans (by decide : 10000000000 ≤ GoldbachOddComp.upper))
  have root : (89000 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast (by omega : 89000 ^ 2 ≤ n)
  apply (le_div_iff₀ (by positivity : 0 < 840 * Real.log (n : ℝ))).2
  calc
    _ ≤ (4 * Real.sqrt n + 24) * (840 * 24) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ ≤ Real.sqrt n * Real.sqrt n := by
      nlinarith [mul_nonneg (sub_nonneg.mpr root) (Real.sqrt_nonneg (n : ℝ))]
    _ = n := Real.mul_self_sqrt (by positivity)

private abbrev OddUpperWindow :=
  ∀ (q a n : ℕ), 53 ≤ q → q ≤ 105 → Odd q → a < q → a.Coprime q →
    8000000000 ≤ n → n ≤ 10000000000 →
    |∑ k ∈ Finset.range (n+1) with k % q = a % q, ArithmeticFunction.vonMangoldt k -
        (n : ℝ) / q.totient| ≤ (n : ℝ) / (840 * Real.log n)

private theorem fullWindow (remaining : OddUpperWindow) : (∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10000000000 : ℕ) → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro q a n h31 h105 ha hc hlo hhi
  have h3 : 3 ≤ q := by omega
  have h10 : n ≤ 10 ^ 10 := hhi
  rcases Nat.even_or_odd q with he | ho
  · apply le_trans _ (windowBudget hlo hhi)
    by_cases h4 : 4 ∣ q
    · exact Conjectures.Cuts.Taskc1e9ee5bea81cca90ce3166c q a n h3 h105 he h4 ha hc hlo h10
    · exact even_layer q a n h3 h105 he h4 ha hc hlo h10
  · by_cases hs : q ≤ 52
    · have bound := odd_small q a n h3 hs ho ha hc hlo h10
      have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      exact bound.trans ((le_add_of_nonneg_right hlog).trans (windowBudget hlo hhi))
    · exact remaining q a n (by omega) h105 ho ha hc hlo hhi


-- Join the two certified odd-modulus ranges at their shared boundary.
theorem Conjectures.Cuts.Taska72f1e6a2739ec34a31b5ec0 : (∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10000000000 : ℕ) → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  apply fullWindow
  intro q a n h53 h105 ho ha hc hlo hhi
  apply le_trans _ (windowBudget hlo hhi)
  by_cases h9 : n ≤ 9000000000
  · exact Conjectures.Cuts.Taskd919199b287c202e8fb43263 q a n (by omega) h105 ho ha hc hlo hhi h9
  · exact Conjectures.Cuts.Task5a10b8e4b80a2d6024199469 q a n (by omega) h105 ho ha hc hlo hhi (by omega)
