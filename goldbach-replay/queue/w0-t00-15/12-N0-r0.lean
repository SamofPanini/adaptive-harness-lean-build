import Mathlib
import ResearchSupport.Defs

namespace Conjectures.Goldbach

private def spectralFactor (c : ℝ) (q : Quaternion ℝ) : Quaternion ℝ :=
  1 - (c : Quaternion ℝ) * (q * (1 - q))

local macro "spectral_components" : tactic =>
  `(tactic|
    first
    | simp <;> ring
      done
    | try simp only [Quaternion.re_mul]
      try simp only [Quaternion.imI_mul]
      try simp only [Quaternion.imJ_mul]
      try simp only [Quaternion.imK_mul]
      try simp only [Quaternion.mul_re]
      try simp only [Quaternion.mul_imI]
      try simp only [Quaternion.mul_imJ]
      try simp only [Quaternion.mul_imK]
      try simp only [QuaternionAlgebra.re_mul]
      try simp only [QuaternionAlgebra.imI_mul]
      try simp only [QuaternionAlgebra.imJ_mul]
      try simp only [QuaternionAlgebra.imK_mul]
      try simp only [QuaternionAlgebra.mul_re]
      try simp only [QuaternionAlgebra.mul_imI]
      try simp only [QuaternionAlgebra.mul_imJ]
      try simp only [QuaternionAlgebra.mul_imK]
      simp [sub_eq_add_neg] <;> ring
      done)

private theorem spectralFactor_re (c : ℝ) (q : Quaternion ℝ) :
    (spectralFactor c q).re =
      1 - c * (q.re * (1 - q.re) + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) := by
  unfold spectralFactor
  spectral_components

private theorem spectralFactor_imI (c : ℝ) (q : Quaternion ℝ) :
    (spectralFactor c q).imI = -(c * ((1 - 2 * q.re) * q.imI)) := by
  unfold spectralFactor
  spectral_components

private theorem spectralFactor_imJ (c : ℝ) (q : Quaternion ℝ) :
    (spectralFactor c q).imJ = -(c * ((1 - 2 * q.re) * q.imJ)) := by
  unfold spectralFactor
  spectral_components

private theorem spectralFactor_imK (c : ℝ) (q : Quaternion ℝ) :
    (spectralFactor c q).imK = -(c * ((1 - 2 * q.re) * q.imK)) := by
  unfold spectralFactor
  spectral_components

private theorem quaternion_zero_of_components (q : Quaternion ℝ)
    (hr : q.re = 0) (hi : q.imI = 0) (hj : q.imJ = 0) (hk : q.imK = 0) :
    q = 0 := by
  rcases q with ⟨r, i, j, k⟩
  change r = 0 at hr
  change i = 0 at hi
  change j = 0 at hj
  change k = 0 at hk
  subst r
  subst i
  subst j
  subst k
  rfl

theorem LiLiuSpectralZeroFreeFactor :
    by
  classical
  exact ∀ (δ μ η : ℝ), 0 < δ → μ ≠ 0 → 0 < η → η < 1 / 2 →
    ((∀ q : Quaternion ℝ, 1 - η < q.re →
        (1 : Quaternion ℝ) - ((4 * μ ^ 2 / δ ^ 2 : ℝ) : Quaternion ℝ) *
          (q * ((1 : Quaternion ℝ) - q)) ≠ 0) ↔
      4 * μ ^ 2 * η * (1 - η) ≤ δ ^ 2) := by
  intro δ μ η hδ hμ hη hhalf
  let c : ℝ := 4 * μ ^ 2 / δ ^ 2
  let t : ℝ := δ ^ 2 / (4 * μ ^ 2)
  have hd : 0 < δ ^ 2 := pow_pos hδ _
  have hm : 0 < 4 * μ ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_ne_zero hμ)
  have hc : c ≠ 0 := ne_of_gt (div_pos hm hd)
  have hct : c * t = 1 := by
    change (4 * μ ^ 2 / δ ^ 2) * (δ ^ 2 / (4 * μ ^ 2)) = 1
    field_simp [hμ, ne_of_gt hδ, ne_of_gt hd, ne_of_gt hm] <;> ring
  change (∀ q : Quaternion ℝ, 1 - η < q.re → spectralFactor c q ≠ 0) ↔
    4 * μ ^ 2 * η * (1 - η) ≤ δ ^ 2
  constructor
  · intro hfree
    by_contra hbound
    have ht : t < η * (1 - η) := by
      apply (div_lt_iff₀ hm).2
      calc
        δ ^ 2 < 4 * μ ^ 2 * η * (1 - η) := lt_of_not_ge hbound
        _ = η * (1 - η) * (4 * μ ^ 2) := by ring
    have hdisc : 0 ≤ 1 - 4 * t := by
      nlinarith only [ht, sq_nonneg (1 - 2 * η)]
    let s := Real.sqrt (1 - 4 * t)
    have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
    have hs₂ : s ^ 2 = 1 - 4 * t := Real.sq_sqrt hdisc
    have hs : 1 - 2 * η < s := by
      by_contra! hle
      have hη₀ : 0 ≤ 1 - 2 * η := by linarith only [hhalf]
      have hmul : 0 ≤ (1 - 2 * η - s) * (1 - 2 * η + s) :=
        mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hη₀ hs₀)
      nlinarith only [ht, hs₂, hmul]
    let x : ℝ := (1 + s) / 2
    have hx : 1 - η < x := by
      change 1 - η < (1 + s) / 2
      linarith only [hs]
    have hxt : x * (1 - x) = t := by
      change ((1 + s) / 2) * (1 - (1 + s) / 2) = t
      nlinarith only [hs₂]
    let q : Quaternion ℝ := ⟨x, 0, 0, 0⟩
    apply hfree q hx
    apply quaternion_zero_of_components
    · rw [spectralFactor_re]
      change 1 - c * (x * (1 - x) + (0 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2) = 0
      simp [hxt, hct]
    · rw [spectralFactor_imI]
      change -(c * ((1 - 2 * x) * 0)) = 0
      simp
    · rw [spectralFactor_imJ]
      change -(c * ((1 - 2 * x) * 0)) = 0
      simp
    · rw [spectralFactor_imK]
      change -(c * ((1 - 2 * x) * 0)) = 0
      simp
  · intro hbound q hq hz
    have hlin : 1 - 2 * q.re ≠ 0 :=
      ne_of_lt (by linarith only [hq, hhalf])
    have imag_zero (u : ℝ) (hu : -(c * ((1 - 2 * q.re) * u)) = 0) : u = 0 := by
      have hmul : c * ((1 - 2 * q.re) * u) = 0 := by simpa using hu
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc)).resolve_left hlin
    have hi : q.imI = 0 := by
      have hp : (spectralFactor c q).imI = 0 :=
        congrArg (fun p : Quaternion ℝ => p.imI) hz
      exact imag_zero _ (spectralFactor_imI c q ▸ hp)
    have hj : q.imJ = 0 := by
      have hp : (spectralFactor c q).imJ = 0 :=
        congrArg (fun p : Quaternion ℝ => p.imJ) hz
      exact imag_zero _ (spectralFactor_imJ c q ▸ hp)
    have hk : q.imK = 0 := by
      have hp : (spectralFactor c q).imK = 0 :=
        congrArg (fun p : Quaternion ℝ => p.imK) hz
      exact imag_zero _ (spectralFactor_imK c q ▸ hp)
    have hr : 1 - c * (q.re * (1 - q.re)) = 0 := by
      have hp : (spectralFactor c q).re = 0 :=
        congrArg (fun p : Quaternion ℝ => p.re) hz
      simpa [spectralFactor_re, hi, hj, hk] using hp
    have hprod : q.re * (1 - q.re) = t := by
      have heq : c * (q.re * (1 - q.re)) = c * t :=
        (sub_eq_zero.mp hr).symm.trans hct.symm
      have hmul : c * (q.re * (1 - q.re) - t) = 0 := by
        rw [mul_sub, heq, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc)
    have ht : η * (1 - η) ≤ t := by
      apply (le_div_iff₀ hm).2
      calc
        η * (1 - η) * (4 * μ ^ 2) = 4 * μ ^ 2 * η * (1 - η) := by ring
        _ ≤ δ ^ 2 := hbound
    have hdiff : 0 < (q.re - (1 - η)) * (q.re - η) :=
      mul_pos (sub_pos.mpr hq) (sub_pos.mpr (by linarith only [hq, hhalf]))
    nlinarith only [hdiff, hprod, ht]

end Conjectures.Goldbach
