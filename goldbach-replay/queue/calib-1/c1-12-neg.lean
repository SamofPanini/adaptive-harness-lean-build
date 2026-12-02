import Mathlib

theorem Conjectures.Goldbach.LiLiuSpectralZeroFreeFactor : (by
  classical
  exact ∀ (δ μ η : ℝ), 0 < δ → μ ≠ 0 → 0 < η → η < 1 / 2 →
    ((∀ q : Quaternion ℝ, 1 - η < q.re →
        (1 : Quaternion ℝ) - ((4 * μ ^ 2 / δ ^ 2 : ℝ) : Quaternion ℝ) *
          (q * ((1 : Quaternion ℝ) - q)) ≠ 0) ↔
      4 * μ ^ 2 * η * (1 - η) ≤ δ ^ 2)) := by
  intro δ μ η hδ hμ hη hη2
  have hμ2 : 0 < μ ^ 2 := by positivity
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hcpos : 0 < 4 * μ ^ 2 / δ ^ 2 := by positivity
  constructor
  · intro h
    by_contra hcon
    rw [not_le] at hcon
    have hr : δ ^ 2 / (4 * μ ^ 2) < η * (1 - η) := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hr0 : 0 < δ ^ 2 / (4 * μ ^ 2) := by positivity
    have hquarter : η * (1 - η) ≤ 1 / 4 := by nlinarith [sq_nonneg (η - 1 / 2)]
    have hs0 : 0 ≤ 1 - 4 * (δ ^ 2 / (4 * μ ^ 2)) := by linarith
    have hs2 : Real.sqrt (1 - 4 * (δ ^ 2 / (4 * μ ^ 2))) ^ 2 = 1 - 4 * (δ ^ 2 / (4 * μ ^ 2)) :=
      Real.sq_sqrt hs0
    have hslow : 1 - 2 * η < Real.sqrt (1 - 4 * (δ ^ 2 / (4 * μ ^ 2))) := by
      apply Real.lt_sqrt_of_sq_lt
      nlinarith
    have hval : (1 : ℝ) - 4 * μ ^ 2 / δ ^ 2 *
        ((1 + Real.sqrt (1 - 4 * (δ ^ 2 / (4 * μ ^ 2)))) / 2 *
          (1 - (1 + Real.sqrt (1 - 4 * (δ ^ 2 / (4 * μ ^ 2)))) / 2)) = 0 := by
      have e1 : (1 + Real.sqrt (1 - 4 * (δ ^ 2 / (4 * μ ^ 2)))) / 2 *
          (1 - (1 + Real.sqrt (1 - 4 * (δ ^ 2 / (4 * μ ^ 2)))) / 2) =
          (1 - Real.sqrt (1 - 4 * (δ ^ 2 / (4 * μ ^ 2))) ^ 2) / 4 := by ring
      rw [e1, hs2]
      field_simp
      ring
    refine h (((1 + Real.sqrt (1 - 4 * (δ ^ 2 / (4 * μ ^ 2)))) / 2 : ℝ) : Quaternion ℝ) ?_ ?_
    · rw [Quaternion.re_coe]
      linarith
    · have hcast : (1 : Quaternion ℝ) - ((4 * μ ^ 2 / δ ^ 2 : ℝ) : Quaternion ℝ) *
          ((((1 + Real.sqrt (1 - 4 * (δ ^ 2 / (4 * μ ^ 2)))) / 2 : ℝ) : Quaternion ℝ) *
            ((1 : Quaternion ℝ) -
              (((1 + Real.sqrt (1 - 4 * (δ ^ 2 / (4 * μ ^ 2)))) / 2 : ℝ) : Quaternion ℝ))) =
          (((1 : ℝ) - 4 * μ ^ 2 / δ ^ 2 *
            ((1 + Real.sqrt (1 - 4 * (δ ^ 2 / (4 * μ ^ 2)))) / 2 *
              (1 - (1 + Real.sqrt (1 - 4 * (δ ^ 2 / (4 * μ ^ 2)))) / 2)) : ℝ) : Quaternion ℝ) := by
        norm_cast
      rw [hcast, hval]
      rfl
  · intro hle q hq h0
    have hhalf : (1 : ℝ) / 2 < q.re := by linarith
    have hre := congrArg (fun z : Quaternion ℝ => z.re) h0
    have hi := congrArg (fun z : Quaternion ℝ => z.imI) h0
    have hj := congrArg (fun z : Quaternion ℝ => z.imJ) h0
    have hk := congrArg (fun z : Quaternion ℝ => z.imK) h0
    simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
      Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe,
      Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero] at hre hi hj hk
    have hfac : ∀ x : ℝ, 4 * μ ^ 2 / δ ^ 2 * (x * (1 - 2 * q.re)) = 0 → x = 0 := by
      intro x hx
      rcases mul_eq_zero.mp hx with h1 | h1
      · exact absurd h1 hcpos.ne'
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · exact h2
        · exfalso
          linarith
    have hb : q.imI = 0 := hfac _ (by linarith)
    have hc : q.imJ = 0 := hfac _ (by linarith)
    have hd : q.imK = 0 := hfac _ (by linarith)
    rw [hb, hc, hd] at hre
    have hlt : q.re * (1 - q.re) < η * (1 - η) := by nlinarith
    have h1 : 4 * μ ^ 2 / δ ^ 2 * (q.re * (1 - q.re)) = 1 := by linarith
    have h2 : 4 * μ ^ 2 / δ ^ 2 * (q.re * (1 - q.re)) < 4 * μ ^ 2 / δ ^ 2 * (η * (1 - η)) :=
      mul_lt_mul_of_pos_left hlt hcpos
    have h3 : 4 * μ ^ 2 / δ ^ 2 * (η * (1 - η)) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hδ2]
      linarith
    linarith
