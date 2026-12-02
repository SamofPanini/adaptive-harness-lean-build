import Mathlib
import ResearchSupport.Defs

private theorem liLiuFactorComponents (a : ℝ) (q : Quaternion ℝ) :
    (1 : Quaternion ℝ) - (a : Quaternion ℝ) * (q * (1 - q)) =
      ⟨1 - a * (q.re * (1 - q.re) + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2),
        a * ((2 * q.re - 1) * q.imI),
        a * ((2 * q.re - 1) * q.imJ),
        a * ((2 * q.re - 1) * q.imK)⟩ := by
  first
  | apply Quaternion.ext
  | apply QuaternionAlgebra.ext
  | ext1
  all_goals
    first
    | simp <;> ring <;> done
    | simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul] <;> ring <;> done
    | simp [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
        QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> ring

private theorem liLiuFactorCriterion (a η : ℝ) (ha : 0 < a)
    (hη : η < 1 / 2) :
    (∀ q : Quaternion ℝ, 1 - η < q.re →
      (1 : Quaternion ℝ) - (a : Quaternion ℝ) * (q * (1 - q)) ≠ 0) ↔
      a * (η * (1 - η)) ≤ 1 := by
  constructor
  · intro h
    by_contra hb
    have ht : 1 / a < η * (1 - η) :=
      (div_lt_iff₀ ha).2 (by
        rw [mul_comm (η * (1 - η)) a]
        exact lt_of_not_ge hb)
    have hbound : (1 / 2 - η) ^ 2 < 1 / 4 - 1 / a := by
      nlinarith only [ht]
    have hrad : 0 ≤ 1 / 4 - 1 / a :=
      le_trans (sq_nonneg _) hbound.le
    let s : ℝ := Real.sqrt (1 / 4 - 1 / a)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = 1 / 4 - 1 / a := Real.sq_sqrt hrad
    have hs : 1 / 2 - η < s := by
      by_contra! hle
      have hsum : 0 ≤ (1 / 2 - η) + s := by
        linarith only [hη, hs0]
      have hprod := mul_nonneg (sub_nonneg.mpr hle) hsum
      nlinarith only [hbound, hs2, hprod]
    let q : Quaternion ℝ := ⟨1 / 2 + s, 0, 0, 0⟩
    have hq : 1 - η < q.re := by
      change 1 - η < 1 / 2 + s
      linarith only [hs]
    have hx : (1 / 2 + s) * (1 - (1 / 2 + s)) = 1 / a := by
      nlinarith only [hs2]
    have hinv : a * (1 / a) = 1 := by
      field_simp [ne_of_gt ha]
    have hre : 1 - a * ((1 / 2 + s) * (1 - (1 / 2 + s))) = 0 := by
      rw [hx, hinv, sub_self]
    apply h q hq
    rw [liLiuFactorComponents]
    ext1 <;> first
    | exact hre
    | simpa [q] using hre
    | simp [q]
  · intro hb q hq hz
    have hlin : 0 < 2 * q.re - 1 := by
      linarith only [hq, hη]
    rw [liLiuFactorComponents] at hz
    have him (x : ℝ) (hx : a * ((2 * q.re - 1) * x) = 0) : x = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (ne_of_gt ha))).resolve_left
        (ne_of_gt hlin)
    have hi : q.imI = 0 :=
      him _ (congrArg (fun z : Quaternion ℝ => z.imI) hz)
    have hj : q.imJ = 0 :=
      him _ (congrArg (fun z : Quaternion ℝ => z.imJ) hz)
    have hk : q.imK = 0 :=
      him _ (congrArg (fun z : Quaternion ℝ => z.imK) hz)
    have hre := congrArg (fun z : Quaternion ℝ => z.re) hz
    change 1 - a * (q.re * (1 - q.re) + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) =
      0 at hre
    have hre' : 1 - a * (q.re * (1 - q.re)) = 0 := by
      simpa [hi, hj, hk] using hre
    have hdiff : 0 < q.re - η := by
      linarith only [hq, hη]
    have hprod := mul_pos (sub_pos.mpr hq) hdiff
    have hdrop : q.re * (1 - q.re) < η * (1 - η) := by
      nlinarith only [hprod]
    have hlt := mul_lt_mul_of_pos_left hdrop ha
    linarith only [hre', hlt, hb]

theorem Conjectures.Goldbach.LiLiuSpectralZeroFreeFactor :
    (by
      classical
      exact ∀ (δ μ η : ℝ), 0 < δ → μ ≠ 0 → 0 < η → η < 1 / 2 →
        ((∀ q : Quaternion ℝ, 1 - η < q.re →
            (1 : Quaternion ℝ) - ((4 * μ ^ 2 / δ ^ 2 : ℝ) : Quaternion ℝ) *
              (q * ((1 : Quaternion ℝ) - q)) ≠ 0) ↔
          4 * μ ^ 2 * η * (1 - η) ≤ δ ^ 2)) := by
  intro δ μ η hδ hμ _ hη
  have hδ2 : 0 < δ ^ 2 := pow_pos hδ 2
  have hμ2 : 0 < μ ^ 2 := sq_pos_of_ne_zero hμ
  have ha : 0 < 4 * μ ^ 2 / δ ^ 2 :=
    div_pos (mul_pos (by norm_num) hμ2) hδ2
  have hscale :
      (4 * μ ^ 2 / δ ^ 2) * (η * (1 - η)) =
        (4 * μ ^ 2 * η * (1 - η)) / δ ^ 2 := by
    simp only [div_eq_mul_inv]
    ring
  exact (liLiuFactorCriterion _ η ha hη).trans (by
    rw [hscale, div_le_iff₀ hδ2, one_mul])
