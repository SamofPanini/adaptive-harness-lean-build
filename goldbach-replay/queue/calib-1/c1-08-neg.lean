import Mathlib
import Conjectures.Cuts.Taskc1e9ee5bea81cca90ce3166c
import Conjectures.Cuts.Task337d615f8aa953b0dd273b3b
import Conjectures.Cuts.Task905e59908c9f54d37df87e29
import Conjectures.Cuts.Taskbffb98889c11e8449d94730c
import Conjectures.Cuts.Taskd919199b287c202e8fb43263
import Conjectures.Cuts.Task5a10b8e4b80a2d6024199469

/-!
Proof of `L-goldbach-cut-6fbd0269e655c6778d9e1985`.

The statement is `|ψ(n; q, a) - n / φ(q)| ≤ 4 √n + log n` for all moduli `3 ≤ q ≤ 105` and `8 * 10^9 ≤ n ≤ 10^10`.
It is assembled from verified rows of the same window family:
* odd moduli: `Taskd919199b287c202e8fb43263`, `Task5a10b8e4b80a2d6024199469`;
* moduli divisible by 4: `Taskc1e9ee5bea81cca90ce3166c`;
* moduli `2 m` with `m` odd (so `m ≤ 52`): the bound `4 √n` for the modulus `m` from `Task905e59908c9f54d37df87e29`
  (odd primes) and `Taskbffb98889c11e8449d94730c` (odd composites), plus the transfer bound `log n` between the
  moduli `2 m` and `m` from `Task337d615f8aa953b0dd273b3b`.
All computations with primes are in those verified modules; this file only combines them.
-/

/-- Odd moduli `3 ≤ m ≤ 52`: the bound `4 √n` without the logarithm, from the verified modules for odd primes
(`Task905e59908c9f54d37df87e29`) and odd composites (`Taskbffb98889c11e8449d94730c`). -/
private theorem odd_small (m a n : ℕ) (h3 : 3 ≤ m) (h52 : m ≤ 52) (ho : Odd m) (ham : a < m)
    (hcop : a.Coprime m) (hlo : 8000000000 ≤ n) (hhi : n ≤ 10 ^ 10) :
    |∑ k ∈ Finset.range (n + 1) with k % m = a % m, ArithmeticFunction.vonMangoldt k -
        (n : ℝ) / (m.totient : ℝ)| ≤ (4 : ℝ) * √(n : ℝ) := by
  by_cases hp : m.Prime
  · exact Conjectures.Cuts.Task905e59908c9f54d37df87e29 m a n h3 h52 ho hp ham hcop hlo hhi
  · exact Conjectures.Cuts.Taskbffb98889c11e8449d94730c m a n h3 h52 ho hp ham hcop hlo hhi

/-- Moduli `q = 2 m` with `m` odd: the class of `a` modulo `2 m` differs from the class of `a` modulo `m`
only by powers of two, so the two sums differ by at most `log n` (verified module `Task337d615f8aa953b0dd273b3b`),
and the totients agree. The reduction follows the one in the verified module `Taskaed3b0d3a855f85f9952a558`. -/
private theorem even_layer (q a n : ℕ) (h3 : 3 ≤ q) (h105 : q ≤ 105) (he : Even q) (h4 : ¬ (4 : ℕ) ∣ q)
    (haq : a < q) (hcop : a.Coprime q) (hlo : 8000000000 ≤ n) (hhi : n ≤ 10 ^ 10) :
    |∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k -
        (n : ℝ) / (q.totient : ℝ)| ≤ (4 : ℝ) * √(n : ℝ) + Real.log (n : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = 2 * m := by
    obtain ⟨k, hk⟩ := he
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
  have hB := odd_small m (a % m) n hm3 hm52 hmodd hlt hcopm hlo hhi
  rw [Nat.mod_mod] at hB
  have hA := Conjectures.Cuts.Task337d615f8aa953b0dd273b3b m a n hmodd haodd
  have htot : (2 * m).totient = m.totient := by
    rw [Nat.totient_mul (Nat.coprime_two_left.mpr hmodd), Nat.totient_two, one_mul]
  rw [htot]
  have key := abs_sub_le
    (∑ k ∈ Finset.range (n + 1) with k % (2 * m) = a % (2 * m), ArithmeticFunction.vonMangoldt k)
    (∑ k ∈ Finset.range (n + 1) with k % m = a % m, ArithmeticFunction.vonMangoldt k)
    ((n : ℝ) / (m.totient : ℝ))
  linarith

theorem Conjectures.Cuts.Task6fbd0269e655c6778d9e1985 :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (10 : ℕ) → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3 := by
  intro q a n h3 h105 haq hcop hlo hhi
  rcases Nat.even_or_odd q with he | ho
  · by_cases h4 : (4 : ℕ) ∣ q
    · exact Conjectures.Cuts.Taskc1e9ee5bea81cca90ce3166c q a n h3 h105 he h4 haq hcop hlo hhi
    · exact even_layer q a n h3 h105 he h4 haq hcop hlo hhi
  · by_cases c : n ≤ 9000000000
    · exact Conjectures.Cuts.Taskd919199b287c202e8fb43263 q a n h3 h105 ho haq hcop hlo hhi c
    · exact Conjectures.Cuts.Task5a10b8e4b80a2d6024199469 q a n h3 h105 ho haq hcop hlo hhi (Nat.lt_of_not_le c)
