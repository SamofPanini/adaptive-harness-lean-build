import Conjectures.Cuts.Task1a84cf0e5a18f577266c9f75
import Conjectures.Cuts.Task37c554ff148b52930367d702
import Conjectures.Cuts.Task205278aa2a17617033c3bd76
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- Combines verified real Chebyshev psi bounds on [10^10, 2.5e10], (2.5e10, 5e10],
-- and [49863999504, 100000612368] from Conjectures.Cuts.Task1a84cf0e5a18f577266c9f75 (buyixian),
-- Conjectures.Cuts.Task37c554ff148b52930367d702 (cediric), and
-- Conjectures.Cuts.Task205278aa2a17617033c3bd76 (gfhdhytghd, via Taska94d632967570e9e5d4aeac8 by qeeweew).

theorem Conjectures.Cuts.Task6f12aa5e951b69594961b022 :
    ∀ x1 ≤ (10 : ℝ) ^ (11 : ℕ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 := by
  intro x1 hhi hlo _
  by_cases h25 : x1 ≤ (25 : ℝ) * (10 : ℝ) ^ (9 : ℕ)
  · exact Conjectures.Cuts.Task1a84cf0e5a18f577266c9f75 x1 hlo h25
  · by_cases h50 : x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (10 : ℕ)
    · exact Conjectures.Cuts.Task37c554ff148b52930367d702 x1 (lt_of_not_ge h25) h50
    · have hgt : (5 : ℝ) * (10 : ℝ) ^ (10 : ℕ) < x1 := lt_of_not_ge h50
      have hlo1 : ((49863999504 : ℕ) : ℝ) ≤ (5 : ℝ) * (10 : ℝ) ^ (10 : ℕ) := by norm_num
      have hhi1 : (10 : ℝ) ^ (11 : ℕ) ≤ ((100000612368 : ℕ) : ℝ) := by norm_num
      exact W11bLeaf.both x1 (le_trans hlo1 hgt.le) (le_trans hhi hhi1)
