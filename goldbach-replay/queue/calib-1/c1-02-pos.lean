import Conjectures.Cuts.Task205278aa2a17617033c3bd76

theorem Conjectures.Cuts.Task31d10d83c9e7c45cb4a3a1a1 : (∀ (x1 : ℝ), (75 : ℝ) * (10 : ℝ) ^ (9 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x hlo hhi
  have h1 : ((49863999504 : ℕ) : ℝ) ≤ x := by
    have h0 : ((49863999504 : ℕ) : ℝ) ≤ (75 : ℝ) * (10 : ℝ) ^ (9 : ℕ) := by norm_num
    exact le_of_lt (lt_of_le_of_lt h0 hlo)
  have h2 : x ≤ ((100000612368 : ℕ) : ℝ) :=
    hhi.trans (by norm_num)
  exact W11bLeaf.both x h1 h2
