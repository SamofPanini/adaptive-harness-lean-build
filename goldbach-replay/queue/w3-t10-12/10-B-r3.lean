import Mathlib
import ResearchSupport.Defs
import Conjectures.Goldbach.FiniteFixedNonunitMangoldt

open Finset
open scoped BigOperators

set_option maxHeartbeats 8000000

namespace EndpointSplitAux

private noncomputable def mass (X q a : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 X).filter (fun n => n % q = a % q),
    ArithmeticFunction.vonMangoldt n

private noncomputable def err (X q a : ℕ) : ℝ :=
  |mass X q a - (X : ℝ) / (q.totient : ℝ)|

private noncomputable def psi (X : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 X, ArithmeticFunction.vonMangoldt n

private lemma mangoldt_nonneg (n : ℕ) :
    0 ≤ ArithmeticFunction.vonMangoldt n :=
  ArithmeticFunction.vonMangoldt_nonneg

private lemma mangoldt_le (n : ℕ) :
    ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
  ArithmeticFunction.vonMangoldt_le_log

private lemma divisor_mass (n : ℕ) :
    (∑ k ∈ n.divisors, ArithmeticFunction.vonMangoldt k) = Real.log (n : ℝ) := by
  first
  | exact ArithmeticFunction.vonMangoldt_sum
  | exact ArithmeticFunction.vonMangoldt_sum n
  | exact?

private lemma sum_fibers {α β R : Type*} [DecidableEq β] [AddCommMonoid R]
    (s : Finset α) (t : Finset β) (f : α → β) (w : α → R)
    (hf : ∀ i ∈ s, f i ∈ t) :
    (∑ j ∈ t, ∑ i ∈ s.filter (fun i => f i = j), w i) = ∑ i ∈ s, w i := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single (f i)]
  · simp
  · intro j hj hne
    simp [Ne.symm hne]
  · intro h
    exact (h (hf i hi)).elim

private lemma uniform_fiber {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] [DecidableEq H] (f : G →* H)
    (hf : Function.Surjective f) (a : H) :
    Fintype.card G =
      Fintype.card H * ((univ : Finset G).filter (fun u => f u = a)).card := by
  classical
  have hc (b : H) :
      ((univ : Finset G).filter (fun u => f u = b)).card =
      ((univ : Finset G).filter (fun u => f u = a)).card := by
    obtain ⟨v, hv⟩ := hf (b⁻¹ * a)
    refine Finset.card_bij (fun u _ => u * v) ?_ ?_ ?_
    · intro u hu
      have hu' := (Finset.mem_filter.mp hu).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hu', hv] <;> group
    · intro u hu w hw he
      exact mul_right_cancel he
    · intro w hw
      have hw' := (Finset.mem_filter.mp hw).2
      refine ⟨w * v⁻¹, ?_, by group⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, map_inv, hw', hv] <;> group
  have h := sum_fibers (univ : Finset G) (univ : Finset H) f
    (fun _ => (1 : ℕ)) (by simp)
  simpa [nsmul_eq_mul, hc] using h.symm

private lemma cast_val {m : ℕ} [NeZero m] (u : ZMod m) :
    ((u.val : ℕ) : ZMod m) = u := by
  first | exact ZMod.natCast_zmod_val u | exact?

private lemma val_inj {m : ℕ} [NeZero m] {u v : ZMod m} (h : u.val = v.val) :
    u = v :=
  (cast_val u).symm.trans ((congrArg (fun n : ℕ => (n : ZMod m)) h).trans (cast_val v))

private lemma coprime_cast {m : ℕ} [NeZero m] {n : ℕ}
    (h : IsUnit (n : ZMod m)) : n.Coprime m := by
  first
  | exact (ZMod.isUnit_iff_coprime n m).mp h
  | exact (ZMod.isUnit_iff_coprime n).mp h
  | exact?

private lemma lift_bound (X d k a : ℕ) (hX : 1 ≤ X) (hd : 0 < d) (hk : 0 < k)
    (ha : a.Coprime d) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ r, r.Coprime (d * k) → err X (d * k) r ≤ B) :
    (X : ℝ) / (d.totient : ℝ) - mass X d a ≤ (k : ℝ) * B ∧
    err X d a ≤ (k : ℝ) * B + ((d * k : ℕ) : ℝ) * Real.log (X : ℝ) := by
  classical
  let m := d * k
  have hm : 0 < m := Nat.mul_pos hd hk
  letI : NeZero d := ⟨hd.ne'⟩
  letI : NeZero m := ⟨hm.ne'⟩
  have hdm : d ∣ m := ⟨k, rfl⟩
  let f : (ZMod m)ˣ →* (ZMod d)ˣ := ZMod.unitsMap hdm
  have hf : Function.Surjective f := by
    dsimp [f]
    first | exact ZMod.unitsMap_surjective hdm | exact?
  let u₀ : (ZMod d)ˣ := ZMod.unitOfCoprime a ha
  have hu₀ : (u₀ : ZMod d) = (a : ZMod d) := rfl
  let F : Finset (ZMod m)ˣ := univ.filter (fun u => f u = u₀)
  let r (u : (ZMod m)ˣ) : ℕ := (u : ZMod m).val
  have hr (u : (ZMod m)ˣ) : (r u : ZMod m) = (u : ZMod m) := cast_val _
  have hrc (u : (ZMod m)ˣ) : (r u).Coprime m := by
    apply coprime_cast
    rw [hr]
    exact u.isUnit
  have hmap (u : (ZMod m)ˣ) (n : ℕ) (h : (u : ZMod m) = (n : ZMod m)) :
      (f u : ZMod d) = (n : ZMod d) := by
    change ZMod.castHom hdm (ZMod d) (u : ZMod m) = _
    rw [h, map_natCast]
  have hrmod (u : (ZMod m)ˣ) (hu : u ∈ F) : r u % d = a % d := by
    have he : f u = u₀ := (Finset.mem_filter.mp hu).2
    have h := hmap u (r u) (hr u).symm
    rw [he, hu₀] at h
    simpa only [ZMod.val_natCast] using congrArg ZMod.val h.symm
  have hcard : F.card ≤ k := by
    let g (u : (ZMod m)ˣ) := r u / d
    have hlt (u : (ZMod m)ˣ) : g u < k := by
      have h : r u < d * k := ZMod.val_lt _
      change r u / d < k
      first
      | exact (Nat.div_lt_iff_lt_mul hd).2 (by simpa [Nat.mul_comm] using h)
      | exact Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using h)
    have hinj : ∀ u ∈ F, ∀ v ∈ F, g u = g v → u = v := by
      intro u hu v hv he
      have hmod := (hrmod u hu).trans (hrmod v hv).symm
      have hru := Nat.mod_add_div (r u) d
      have hrv := Nat.mod_add_div (r v) d
      change r u / d = r v / d at he
      rw [hmod, he] at hru
      exact Units.ext (val_inj (hru.symm.trans hrv))
    have himage : F.image g ⊆ range k := by
      intro j hj
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (hlt u)
    have hce : F.card = (F.image g).card := by
      refine Finset.card_bij (fun u _ => g u) ?_ hinj ?_
      · intro u hu
        exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
      · intro j hj
        obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hj
        exact ⟨u, hu, he⟩
    rw [hce]
    simpa using Finset.card_le_card himage
  have htot : m.totient = d.totient * F.card := by
    have hh := uniform_fiber f hf u₀
    first
    | simpa only [ZMod.card_units_eq_totient, F] using hh
    | simpa only [← Nat.totient_eq_card_units, F] using hh
    | simpa only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, F] using hh
    | have h₁ : Fintype.card (ZMod m)ˣ = m.totient := by exact?
      have h₂ : Fintype.card (ZMod d)ˣ = d.totient := by exact?
      simpa only [h₁, h₂, F] using hh
  have hmain : (F.card : ℝ) * ((X : ℝ) / (m.totient : ℝ)) =
      (X : ℝ) / (d.totient : ℝ) := by
    have hm' : 0 < m.totient := by
      first | exact Nat.totient_pos.mpr hm | exact Nat.totient_pos.mpr hm.ne' | exact?
    have hd' : 0 < d.totient := by
      first | exact Nat.totient_pos.mpr hd | exact Nat.totient_pos.mpr hd.ne' | exact?
    have hmR : (m.totient : ℝ) ≠ 0 := by exact_mod_cast hm'.ne'
    have hdR : (d.totient : ℝ) ≠ 0 := by exact_mod_cast hd'.ne'
    have htR : (m.totient : ℝ) = (d.totient : ℝ) * (F.card : ℝ) := by exact_mod_cast htot
    calc
      _ = ((F.card : ℝ) * (X : ℝ)) / (m.totient : ℝ) := by ring
      _ = _ := by
        apply (div_eq_div_iff hmR hdR).2
        rw [htR]
        ring
  let I := (Icc 1 X).filter (fun n => n % d = a % d)
  let good := I.filter (fun n => n.Coprime m)
  let bad := I.filter (fun n => ¬ n.Coprime m)
  let lift (n : ℕ) : (ZMod m)ˣ :=
    if h : n.Coprime m then ZMod.unitOfCoprime n h else 1
  have hlift (n : ℕ) (hn : n.Coprime m) : (lift n : ZMod m) = (n : ZMod m) := by
    dsimp only [lift]
    rw [dif_pos hn] <;> rfl
  have hmaps : ∀ n ∈ good, lift n ∈ F := by
    intro n hn
    have hnI := (Finset.mem_filter.mp hn).1
    have hnc := (Finset.mem_filter.mp hn).2
    have hmod := (Finset.mem_filter.mp hnI).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, Units.ext ?_⟩
    rw [hmap (lift n) n (hlift n hnc), hu₀]
    apply val_inj
    simpa only [ZMod.val_natCast] using hmod
  have hclass (u : (ZMod m)ˣ) (hu : u ∈ F) :
      good.filter (fun n => lift n = u) =
        (Icc 1 X).filter (fun n => n % m = r u % m) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hng, he⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnI, hnc⟩ := Finset.mem_filter.mp hng
      apply Finset.mem_filter.mpr
      refine ⟨(Finset.mem_filter.mp hnI).1, ?_⟩
      have h := (hlift n hnc).symm.trans
        ((congrArg (fun z : (ZMod m)ˣ => (z : ZMod m)) he).trans (hr u).symm)
      simpa only [ZMod.val_natCast] using congrArg ZMod.val h
    · intro hn
      obtain ⟨hnI, hmod⟩ := Finset.mem_filter.mp hn
      have hnz : (n : ZMod m) = (r u : ZMod m) := by
        apply val_inj
        simpa only [ZMod.val_natCast] using hmod
      have hnu := hnz.trans (hr u)
      have hnc : n.Coprime m := by
        apply coprime_cast
        rw [hnu]
        exact u.isUnit
      have hnd : n % d = a % d := by
        have h := hmap u n hnu.symm
        have he : f u = u₀ := (Finset.mem_filter.mp hu).2
        rw [he, hu₀] at h
        simpa only [ZMod.val_natCast] using congrArg ZMod.val h.symm
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hnI, hnd⟩, hnc⟩,
          Units.ext ((hlift n hnc).trans hnu)⟩
  have hgood : (∑ u ∈ F, mass X m (r u)) =
      ∑ n ∈ good, ArithmeticFunction.vonMangoldt n := by
    calc
      _ = ∑ u ∈ F, ∑ n ∈ good.filter (fun n => lift n = u),
          ArithmeticFunction.vonMangoldt n := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [hclass u hu] <;> rfl
      _ = _ := sum_fibers good F lift (fun n => ArithmeticFunction.vonMangoldt n) hmaps
  have hsplit : mass X d a = (∑ n ∈ good, ArithmeticFunction.vonMangoldt n) +
      ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n := by
    change (∑ n ∈ I, ArithmeticFunction.vonMangoldt n) = _
    simp only [good, bad, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases h : n.Coprime m <;> simp [h]
  have hb0 : 0 ≤ ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg (fun n _ => mangoldt_nonneg n)
  have hbad : (∑ n ∈ bad, ArithmeticFunction.vonMangoldt n) ≤
      (m : ℝ) * Real.log (X : ℝ) := by
    have hs : bad ⊆ (range (X + 1)).filter (fun n => ¬ n.Coprime m) := by
      intro n hn
      obtain ⟨hi, hnc⟩ := Finset.mem_filter.mp hn
      have hnX := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnc⟩
    have hpc : m.primeFactors.card ≤ m := by
      have hs' : m.primeFactors ⊆ Icc 1 m := by
        intro p hp
        have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
        have hpd : p ∣ m := (Nat.mem_primeFactors.mp hp).2.1
        exact Finset.mem_Icc.mpr ⟨hpp.pos, Nat.le_of_dvd hm hpd⟩
      simpa [Nat.card_Icc] using Finset.card_le_card hs'
    calc
      _ ≤ ∑ n ∈ (range (X + 1)).filter (fun n => ¬ n.Coprime m),
          ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => mangoldt_nonneg n)
      _ ≤ (m.primeFactors.card : ℝ) * Real.log (X : ℝ) :=
        Conjectures.Goldbach.FiniteFixedNonunitMangoldt m X hm hX
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hpc)
        (Real.log_nonneg (by exact_mod_cast hX))
  let delta (u : (ZMod m)ˣ) := mass X m (r u) - (X : ℝ) / (m.totient : ℝ)
  have hbound' (u : (ZMod m)ˣ) : |delta u| ≤ B :=
    hbound (r u) (hrc u)
  have hdelta :
      (∑ u ∈ F, delta u) =
        (∑ n ∈ good, ArithmeticFunction.vonMangoldt n) - (X : ℝ) / (d.totient : ℝ) := by
    simp only [delta, Finset.sum_sub_distrib, hgood, Finset.sum_const, nsmul_eq_mul, hmain]
  have hupper : (∑ u ∈ F, delta u) ≤ ∑ _u ∈ F, B :=
    Finset.sum_le_sum (fun u _ => (abs_le.mp (hbound' u)).2)
  have hlower : (∑ _u ∈ F, -B) ≤ ∑ u ∈ F, delta u :=
    Finset.sum_le_sum (fun u _ => (abs_le.mp (hbound' u)).1)
  rw [hdelta] at hupper hlower
  simp only [Finset.sum_const, nsmul_eq_mul, mul_neg] at hupper hlower
  have hKB : (F.card : ℝ) * B ≤ (k : ℝ) * B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB
  have hloss : 0 ≤ (m : ℝ) * Real.log (X : ℝ) := hb0.trans hbad
  constructor
  · linarith only [hlower, hsplit, hb0, hKB]
  · change |mass X d a - (X : ℝ) / (d.totient : ℝ)| ≤
      (k : ℝ) * B + (m : ℝ) * Real.log (X : ℝ)
    apply abs_le.mpr
    constructor <;> linarith only [hlower, hupper, hsplit, hb0, hbad, hKB, hloss]

private lemma half_sq (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = x := by
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hx]

private lemma mul_le_div_iff {d k N : ℕ} (hd : 0 < d) :
    d * k ≤ N ↔ k ≤ N / d := by
  rw [Nat.mul_comm d k]
  exact (Nat.le_div_iff_mul_le hd).symm

private lemma weighted_tail (D N : ℕ) (B : ℕ → ℝ) (L : ℝ)
    (hB : ∀ m ∈ Icc (D + 1) N, 0 ≤ B m)
    (hL : ∀ m ∈ Icc (D + 1) N, Real.log (m : ℝ) ≤ L) :
    (∑ d ∈ Icc 1 D, ∑ k ∈ Icc (D / d + 1) (N / d),
      ArithmeticFunction.vonMangoldt k * B (d * k)) ≤
      L * ∑ m ∈ Icc (D + 1) N, B m := by
  classical
  let T := Icc (D + 1) N
  let f (p : ℕ × ℕ) := p.1 * p.2
  let P := ((Icc 1 D) ×ˢ (Icc 1 N)).filter (fun p : ℕ × ℕ => f p ∈ T)
  let w (p : ℕ × ℕ) := ArithmeticFunction.vonMangoldt p.2 * B (f p)
  have hslice (d : ℕ) (hd : d ∈ Icc 1 D) :
      (Icc 1 N).filter (fun k => d * k ∈ T) = Icc (D / d + 1) (N / d) := by
    have hd₁ : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd' : 0 < d := hd₁
    ext k
    have h₁ := mul_le_div_iff (d := d) (k := k) (N := D) hd'
    have h₂ := mul_le_div_iff (d := d) (k := k) (N := N) hd'
    constructor
    · intro hk
      have hkT : d * k ∈ Icc (D + 1) N := (Finset.mem_filter.mp hk).2
      obtain ⟨hlow, hupp⟩ := Finset.mem_Icc.mp hkT
      apply Finset.mem_Icc.mpr
      refine ⟨?_, h₂.mp hupp⟩
      by_contra! h
      have hh := h₁.mpr (show k ≤ D / d by omega)
      omega
    · intro hk
      obtain ⟨hlow, hupp⟩ := Finset.mem_Icc.mp hk
      have hk₁ : 1 ≤ k := (show 1 ≤ D / d + 1 by omega).trans hlow
      have hk' : k ≤ d * k := calc
        k = 1 * k := (Nat.one_mul k).symm
        _ ≤ d * k := Nat.mul_le_mul_right k hd₁
      have hdk := h₂.mpr hupp
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk₁, hk'.trans hdk⟩, ?_⟩
      change d * k ∈ Icc (D + 1) N
      refine Finset.mem_Icc.mpr ⟨?_, hdk⟩
      by_contra! h
      have hh := h₁.mp (show d * k ≤ D by omega)
      omega
  have hs :
      (∑ d ∈ Icc 1 D, ∑ k ∈ Icc (D / d + 1) (N / d),
        ArithmeticFunction.vonMangoldt k * B (d * k)) = ∑ p ∈ P, w p := by
    calc
      _ = ∑ d ∈ Icc 1 D, ∑ k ∈ Icc 1 N,
          if f (d, k) ∈ T then w (d, k) else 0 := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [← hslice d hd, Finset.sum_filter]
      _ = ∑ p ∈ (Icc 1 D) ×ˢ (Icc 1 N), if f p ∈ T then w p else 0 := by
        rw [Finset.sum_product]
      _ = _ := by simp only [P, Finset.sum_filter]
  have hmem : ∀ p ∈ P, f p ∈ T := fun p hp => (Finset.mem_filter.mp hp).2
  rw [hs, ← sum_fibers P T f w hmem]
  change (∑ m ∈ T, ∑ p ∈ P.filter (fun p => f p = m), w p) ≤
    L * ∑ m ∈ T, B m
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  let U := P.filter (fun p => f p = m)
  have hm0 : m ≠ 0 := by
    have := (Finset.mem_Icc.mp hm).1
    omega
  have hi (p : ℕ × ℕ) (hp : p ∈ U) (p' : ℕ × ℕ) (hp' : p' ∈ U)
      (he : p.2 = p'.2) : p = p' := by
    have hp₁ : p.1 * p.2 = m := (Finset.mem_filter.mp hp).2
    have hp₂ : p'.1 * p'.2 = m := (Finset.mem_filter.mp hp').2
    have hpP : p ∈ (Icc 1 D) ×ˢ (Icc 1 N) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have hk : 0 < p.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hpP).2).1
    rw [← he] at hp₂
    have hh := hp₁.trans hp₂.symm
    apply Prod.ext _ he
    first
    | exact mul_right_cancel₀ hk.ne' hh
    | exact Nat.eq_of_mul_eq_mul_right hk hh
    | exact?
  have hu : U.image Prod.snd ⊆ m.divisors := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    have h : p.1 * p.2 = m := (Finset.mem_filter.mp hp).2
    exact Nat.mem_divisors.mpr ⟨⟨p.1, by simpa [Nat.mul_comm] using h.symm⟩, hm0⟩
  have hu' : (∑ p ∈ U, ArithmeticFunction.vonMangoldt p.2) ≤ Real.log (m : ℝ) := by
    calc
      _ = ∑ k ∈ U.image Prod.snd, ArithmeticFunction.vonMangoldt k := by
        symm
        apply Finset.sum_image
        intro p hp p' hp' he
        exact hi p hp p' hp' he
      _ ≤ ∑ k ∈ m.divisors, ArithmeticFunction.vonMangoldt k :=
        Finset.sum_le_sum_of_subset_of_nonneg hu (fun k _ _ => mangoldt_nonneg k)
      _ = _ := divisor_mass m
  change (∑ p ∈ U, w p) ≤ L * B m
  calc
    _ = ∑ p ∈ U, ArithmeticFunction.vonMangoldt p.2 * B m := by
      apply Finset.sum_congr rfl
      intro p hp
      have he : f p = m := (Finset.mem_filter.mp hp).2
      change ArithmeticFunction.vonMangoldt p.2 * B (f p) =
        ArithmeticFunction.vonMangoldt p.2 * B m
      rw [he]
    _ = (∑ p ∈ U, ArithmeticFunction.vonMangoldt p.2) * B m := by
      rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hu'.trans (hL m hm)) (hB m hm)

private def TailHyp : Prop :=
  ∀ A : ℝ, 0 < A → ∀ b : ℝ, 0 < b → ∃ B : ℕ → ℝ, ∃ X₀ : ℕ,
    ∀ X ≥ X₀,
      (∀ q ∈ Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ) * Real.log (X : ℝ) ^ (-b)⌋₊ + 1)
        ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊, ∀ a, a.Coprime q → err X q a ≤ B q) ∧
      ∑ q ∈ Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ) * Real.log (X : ℝ) ^ (-b)⌋₊ + 1)
        ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊, B q ≤ (X : ℝ) / Real.log (X : ℝ) ^ A

private lemma low_psi (h : TailHyp) :
    ∃ P : ℕ, 1 ≤ P ∧ ∀ X ≥ P, (X : ℝ) / 2 ≤ psi X := by
  unfold TailHyp at h
  obtain ⟨B, X₀, hB⟩ := h 1 zero_lt_one 1 zero_lt_one
  let R : ℝ := max 16 (Real.exp 16)
  let P := max X₀ (⌊R⌋₊ + 1)
  have hP : 1 ≤ P := (show 1 ≤ ⌊R⌋₊ + 1 by omega).trans (le_max_right X₀ _)
  refine ⟨P, hP, ?_⟩
  intro X hXP
  have hXX₀ : X₀ ≤ X := (le_max_left X₀ _).trans hXP
  have hlarge : R ≤ (X : ℝ) := by
    have hc : (⌊R⌋₊ : ℝ) + 1 ≤ (X : ℝ) := by
      exact_mod_cast (show ⌊R⌋₊ + 1 ≤ X from (le_max_right X₀ _).trans hXP)
    exact (Nat.lt_floor_add_one R).le.trans hc
  let L := Real.log (X : ℝ)
  let t := (X : ℝ) ^ (1 / 2 : ℝ)
  let N := ⌊t⌋₊
  let D := ⌊t * L ^ (-(1 : ℝ))⌋₊
  have hx : (16 : ℝ) ≤ X := (le_max_left 16 (Real.exp 16)).trans hlarge
  have hx₁ : 1 ≤ X := hP.trans hXP
  have hL : 16 ≤ L := by
    change 16 ≤ Real.log (X : ℝ)
    rw [← Real.log_exp (16 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right 16 (Real.exp 16)).trans hlarge)
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht2 : t ^ 2 = (X : ℝ) := half_sq _ (by positivity)
  have ht : 4 ≤ t := by
    by_contra! hh
    nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < 4 + t by linarith)]
  have hd : (D : ℝ) ≤ t / 16 := by
    have hpower : L ^ (-(1 : ℝ)) = L⁻¹ := by
      rw [Real.rpow_neg (by linarith : 0 ≤ L), Real.rpow_one]
    have hd' : (D : ℝ) ≤ t * L ^ (-(1 : ℝ)) :=
      Nat.floor_le (mul_nonneg ht0 (Real.rpow_nonneg (by linarith : 0 ≤ L) _))
    rw [hpower, ← div_eq_mul_inv] at hd'
    exact hd'.trans (div_le_div_of_nonneg_left ht0 (by norm_num) hL)
  have hn : t < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hn' : (N : ℝ) ≤ t := Nat.floor_le ht0
  have hDN : D ≤ N := by
    exact_mod_cast (show (D : ℝ) ≤ N by linarith)
  have hcount : t / 2 ≤ ((Icc (D + 1) N).card : ℝ) := by
    have hc : (Icc (D + 1) N).card = N - D := by
      rw [Nat.card_Icc]
      omega
    rw [hc, Nat.cast_sub hDN]
    linarith
  obtain ⟨hb, hsum⟩ := hB X hXX₀
  change (∀ q ∈ Icc (D + 1) N, ∀ a, a.Coprime q → err X q a ≤ B q) at hb
  change (∑ q ∈ Icc (D + 1) N, B q) ≤ (X : ℝ) / L ^ (1 : ℝ) at hsum
  rw [Real.rpow_one] at hsum
  by_contra! hsmall
  have heach (q : ℕ) (hq : q ∈ Icc (D + 1) N) : (X : ℝ) / 2 ≤ t * B q := by
    have hq0 : 0 < q := by
      have := (Finset.mem_Icc.mp hq).1
      omega
    have hb0 : 0 ≤ B q := (abs_nonneg _).trans (hb q hq 1 (by simp))
    have hh := (lift_bound X 1 q 0 hx₁ (by decide) hq0 (by simp) (B q) hb0
      (by simpa only [one_mul] using hb q hq)).1
    have hmass : mass X 1 0 = psi X := by simp [mass, psi]
    rw [hmass] at hh
    simp only [Nat.totient_one, Nat.cast_one, div_one] at hh
    have hqN : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).2
    exact (show (X : ℝ) / 2 ≤ (q : ℝ) * B q by linarith only [hh, hsmall]).trans
      (mul_le_mul_of_nonneg_right (hqN.trans hn') hb0)
  have hh : (∑ _q ∈ Icc (D + 1) N, (X : ℝ) / 2) ≤
      ∑ q ∈ Icc (D + 1) N, t * B q :=
    Finset.sum_le_sum heach
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hh
  have hdiv : (X : ℝ) / L ≤ (X : ℝ) / 16 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hL
  have hlow := mul_le_mul_of_nonneg_right hcount (show 0 ≤ (X : ℝ) / 2 by positivity)
  have hhigh := mul_le_mul_of_nonneg_left (hsum.trans hdiv) ht0
  have hp := mul_pos (show 0 < t by linarith) (show 0 < (X : ℝ) by linarith)
  nlinarith only [hlow.trans (hh.trans hhigh), hp]

end EndpointSplitAux

open EndpointSplitAux in
theorem Conjectures.Goldbach.BvEndpointSplit :
    let E := fun (X q a : ℕ) => |∑ n ∈ (Finset.Icc 1 X).filter (fun n => Nat.mod n q = Nat.mod a q), (ArithmeticFunction.vonMangoldt : ℕ → ℝ) n - (X : ℝ) / (q.totient : ℝ)|
(∀ A : ℝ, 0 < A → ∀ b : ℝ, 0 < b → ∃ B : ℕ → ℝ, ∃ X0 : ℕ, ∀ X ≥ X0,
  (∀ q ∈ Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (-b)⌋₊ + 1) ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊, ∀ a, Nat.Coprime a q → E X q a ≤ B q) ∧
  ∑ q ∈ Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (-b)⌋₊ + 1) ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊, B q ≤ (X : ℝ) / Real.log (X : ℝ) ^ A) →
∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, ∀ X : ℕ, (X : ℝ) ≥ X0 →
  ∃ B : ℕ → ℝ, (∀ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊, ∀ a, Nat.Coprime a q → E X q a ≤ B q) ∧
  ∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊, B q ≤ C * (X : ℝ) / Real.log (X : ℝ) ^ A := by
  classical
  dsimp only
  intro h A hA
  have htailHyp : TailHyp := h
  obtain ⟨P, hP, hpsi⟩ := low_psi htailHyp
  let b := A + 2
  unfold TailHyp at htailHyp
  obtain ⟨B, X₀, hB⟩ := htailHyp (A + 1) (by linarith) b (by dsimp [b]; linarith)
  refine ⟨6, by norm_num, max (X₀ : ℝ) (Real.exp ((P : ℝ) + 16)), ?_⟩
  intro X hX
  have hXX₀ : X₀ ≤ X := by
    exact_mod_cast ((le_max_left (X₀ : ℝ) (Real.exp ((P : ℝ) + 16))).trans hX)
  let L := Real.log (X : ℝ)
  let t := (X : ℝ) ^ (1 / 2 : ℝ)
  let N := ⌊t⌋₊
  let D := ⌊t * L ^ (-b)⌋₊
  let T := Icc (D + 1) N
  have hxexp : Real.exp ((P : ℝ) + 16) ≤ (X : ℝ) :=
    (le_max_right (X₀ : ℝ) (Real.exp ((P : ℝ) + 16))).trans hX
  have hx0 : 0 < (X : ℝ) := (Real.exp_pos _).trans_le hxexp
  have hx₁ : 1 ≤ X := by
    have hne : X ≠ 0 := by exact_mod_cast hx0.ne'
    omega
  have hp0 : (0 : ℝ) ≤ P := by positivity
  have hL : (P : ℝ) + 16 ≤ L := by
    have hh := Real.log_le_log (Real.exp_pos ((P : ℝ) + 16)) hxexp
    rwa [Real.log_exp] at hh
  have hL₀ : 0 < L := by linarith
  have hL₁ : 1 ≤ L := by linarith
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht2 : t ^ 2 = (X : ℝ) := half_sq _ hx0.le
  have ht₁ : 1 ≤ t := by
    have hxR : (1 : ℝ) ≤ X := by exact_mod_cast hx₁
    by_contra! hh
    nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < 1 + t by linarith)]
  have htX : t ≤ (X : ℝ) := by
    nlinarith only [ht2, mul_nonneg ht (sub_nonneg.mpr ht₁)]
  have hN : (N : ℝ) ≤ t := Nat.floor_le ht
  have htN : t < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hD : (D : ℝ) ≤ t / L ^ b := by
    have hh : (D : ℝ) ≤ t * L ^ (-b) :=
      Nat.floor_le (mul_nonneg ht (Real.rpow_nonneg hL₀.le _))
    rwa [Real.rpow_neg hL₀.le, ← div_eq_mul_inv] at hh
  have hb2 : L ^ (2 : ℕ) ≤ L ^ b := by
    have hb' : (2 : ℝ) ≤ b := by dsimp [b]; linarith
    have hh : L ^ ((2 : ℕ) : ℝ) ≤ L ^ b :=
      Real.rpow_le_rpow_of_exponent_le hL₁ (by exact_mod_cast hb')
    simpa only [Real.rpow_natCast] using hh
  have hL2 : 0 < L ^ (2 : ℕ) := pow_pos hL₀ _
  have hD2 : (D : ℝ) ≤ t / L ^ (2 : ℕ) :=
    hD.trans (div_le_div_of_nonneg_left ht hL2 hb2)
  have hDN : D ≤ N := by
    have hdt : (D : ℝ) ≤ t :=
      hD2.trans (div_le_self ht (by nlinarith [mul_nonneg hL₀.le (sub_nonneg.mpr hL₁)]))
    change D ≤ ⌊t⌋₊
    first | exact Nat.le_floor hdt | exact (Nat.le_floor_iff ht).mpr hdt
  obtain ⟨hbound, hsum⟩ := hB X hXX₀
  change (∀ m ∈ T, ∀ a, a.Coprime m → err X m a ≤ B m) at hbound
  change (∑ m ∈ T, B m) ≤ (X : ℝ) / L ^ (A + 1) at hsum
  have hB0 (m : ℕ) (hm : m ∈ T) : 0 ≤ B m :=
    (abs_nonneg _).trans (hbound m hm 1 (by simp))
  have hlog (m : ℕ) (hm : m ∈ T) : Real.log (m : ℝ) ≤ L := by
    have hm0 : 0 < m := by
      have := (Finset.mem_Icc.mp hm).1
      omega
    have hmN : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
    exact Real.log_le_log (by exact_mod_cast hm0) (hmN.trans (hN.trans htX))
  let W (d : ℕ) :=
    ∑ k ∈ Icc (D / d + 1) (N / d), ArithmeticFunction.vonMangoldt k * B (d * k)
  let U := t * L
  have hsmall (d : ℕ) (hd : d ∈ Icc 1 D) (a : ℕ) (ha : a.Coprime d) :
      err X d a ≤ 4 * W d + U := by
    obtain ⟨hd0, hdD⟩ := Finset.mem_Icc.mp hd
    let Y := N / d
    let M := D / d
    let J := Icc (M + 1) Y
    have hm (k : ℕ) (hk : k ∈ J) : d * k ∈ T := by
      obtain ⟨hkl, hku⟩ := Finset.mem_Icc.mp hk
      change M + 1 ≤ k at hkl
      apply Finset.mem_Icc.mpr
      constructor
      · have hh : d * k ≤ D ↔ k ≤ M := mul_le_div_iff hd0
        by_contra! hc
        have := hh.mp (show d * k ≤ D by omega)
        omega
      · exact (mul_le_div_iff hd0).2 hku
    have hdiv : N < d * (Y + 1) := calc
      N = N % d + d * Y := (Nat.mod_add_div N d).symm
      _ < d + d * Y := Nat.add_lt_add_right (Nat.mod_lt N hd0) _
      _ = d * (Y + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    have htY : t < (d : ℝ) * ((Y : ℝ) + 1) := by
      have h : N + 1 ≤ d * (Y + 1) := hdiv
      have hh : (N : ℝ) + 1 ≤ (d : ℝ) * ((Y : ℝ) + 1) := by exact_mod_cast h
      exact htN.trans_le hh
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
    have hdD' : (d : ℝ) ≤ D := by exact_mod_cast hdD
    have hdt : (d : ℝ) * L ^ 2 ≤ t :=
      (le_div_iff₀ hL2).mp (hdD'.trans hD2)
    have hYlarge : L ^ 2 < (Y : ℝ) + 1 := by
      by_contra! hh
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hh hdR.le)) (hdt.trans_lt htY)
    have hY : P ≤ Y := by
      by_contra! hh
      have hn : (Y : ℝ) + 1 ≤ P := by
        exact_mod_cast (show Y + 1 ≤ P by omega)
      have hLL : L ≤ L ^ 2 := by
        nlinarith only [mul_nonneg hL₀.le (sub_nonneg.mpr hL₁)]
      linarith only [hYlarge, hn, hLL, hL]
    have hMDnat : d * M ≤ D := (mul_le_div_iff hd0).2 le_rfl
    have hMD : (d : ℝ) * (M : ℝ) ≤ D := by exact_mod_cast hMDnat
    have hYM : M ≤ Y := (mul_le_div_iff hd0).1 (hMDnat.trans hDN)
    have hML : (M : ℝ) * L ≤ (Y : ℝ) / 4 := by
      have hMD' : (d : ℝ) * (M : ℝ) * L ^ 2 ≤ t :=
        (le_div_iff₀ hL2).mp (hMD.trans hD2)
      have hMY : (M : ℝ) * L ^ 2 < (Y : ℝ) + 1 := by
        by_contra! hh
        have hh' := mul_le_mul_of_nonneg_left hh hdR.le
        rw [← mul_assoc] at hh'
        exact (not_lt_of_ge hh') (hMD'.trans_lt htY)
      have h1 : (1 : ℝ) ≤ Y := by exact_mod_cast (hP.trans hY)
      have hh := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) M) hL₀.le)
        (show 0 ≤ L - 8 by linarith)
      nlinarith only [hMY, hh, h1]
    have hpsiM : psi M ≤ (M : ℝ) * L := by
      have hMN : M ≤ N := hYM.trans (Nat.div_le_self _ _)
      have hNX : N ≤ X := by exact_mod_cast (hN.trans htX)
      have hMX : M ≤ X := hMN.trans hNX
      calc
        psi M ≤ ∑ n ∈ Icc 1 M, L := by
          apply Finset.sum_le_sum
          intro n hn
          obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hn
          exact (mangoldt_le n).trans
            (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnM.trans hMX))
        _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]
    let S := ∑ k ∈ J, ArithmeticFunction.vonMangoldt k
    have hsplit : psi Y = psi M + S := by
      have hu : Icc 1 M ∪ J = Icc 1 Y := by
        ext k
        simp only [J, Finset.mem_union, Finset.mem_Icc]
        omega
      have hdj : Disjoint (Icc 1 M) J := by
        rw [Finset.disjoint_left]
        intro k hk hk'
        have hh := (Finset.mem_Icc.mp hk).2
        have hh' : M + 1 ≤ k := (Finset.mem_Icc.mp hk').1
        omega
      change (∑ k ∈ Icc 1 Y, ArithmeticFunction.vonMangoldt k) =
        (∑ k ∈ Icc 1 M, ArithmeticFunction.vonMangoldt k) +
          ∑ k ∈ J, ArithmeticFunction.vonMangoldt k
      rw [← hu, Finset.sum_union hdj]
    have hS : (Y : ℝ) / 4 ≤ S := by linarith only [hpsi Y hY, hpsiM, hsplit, hML]
    have hS0 : 0 < S := by
      have hy1 : (1 : ℝ) ≤ Y := by exact_mod_cast (hP.trans hY)
      linarith only [hy1, hS]
    have hkbound (k : ℕ) (hk : k ∈ J) :
        err X d a ≤ (Y : ℝ) * B (d * k) + U := by
      have hmem := hm k hk
      have hk0 : 0 < k := by
        have hh : M + 1 ≤ k := (Finset.mem_Icc.mp hk).1
        omega
      have hkY : (k : ℝ) ≤ Y := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      have hmN : ((d * k : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hmem).2
      exact (lift_bound X d k a hx₁ hd0 hk0 ha (B (d * k)) (hB0 _ hmem)
        (hbound _ hmem)).2.trans
        (add_le_add (mul_le_mul_of_nonneg_right hkY (hB0 _ hmem))
          (mul_le_mul_of_nonneg_right (hmN.trans hN) hL₀.le))
    have hmul : S * err X d a ≤ (Y : ℝ) * W d + S * U := by
      change (∑ k ∈ J, ArithmeticFunction.vonMangoldt k) * err X d a ≤
        (Y : ℝ) * (∑ k ∈ J, ArithmeticFunction.vonMangoldt k * B (d * k)) +
          (∑ k ∈ J, ArithmeticFunction.vonMangoldt k) * U
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k hk
      calc
        _ ≤ ArithmeticFunction.vonMangoldt k * ((Y : ℝ) * B (d * k) + U) :=
          mul_le_mul_of_nonneg_left (hkbound k hk) (mangoldt_nonneg k)
        _ = _ := by ring
    have hW : 0 ≤ W d :=
      Finset.sum_nonneg (fun k hk => mul_nonneg (mangoldt_nonneg k) (hB0 _ (hm k hk)))
    have hw := mul_le_mul_of_nonneg_right (show (Y : ℝ) ≤ 4 * S by linarith only [hS]) hW
    have hmul' : S * err X d a ≤ S * (4 * W d + U) := by
      calc
        _ ≤ (Y : ℝ) * W d + S * U := hmul
        _ ≤ (4 * S) * W d + S * U := add_le_add hw le_rfl
        _ = _ := by ring
    by_contra! hh
    exact (not_lt_of_ge hmul') (mul_lt_mul_of_pos_left hh hS0)
  let B' (q : ℕ) := if q ≤ D then 4 * W q + U else B q
  refine ⟨B', ?_, ?_⟩
  · intro q hq a ha
    change err X q a ≤ B' q
    obtain ⟨hq1, hqN⟩ := Finset.mem_Icc.mp hq
    by_cases hqD : q ≤ D
    · simpa [B', hqD] using hsmall q (Finset.mem_Icc.mpr ⟨hq1, hqD⟩) a ha
    · have hqT : q ∈ T := Finset.mem_Icc.mpr ⟨by omega, hqN⟩
      simpa [B', hqD] using hbound q hqT a ha
  · change (∑ q ∈ Icc 1 N, B' q) ≤ 6 * (X : ℝ) / L ^ A
    have hu : Icc 1 D ∪ T = Icc 1 N := by
      ext q
      simp only [T, Finset.mem_union, Finset.mem_Icc]
      omega
    have hdj : Disjoint (Icc 1 D) T := by
      rw [Finset.disjoint_left]
      intro q hq hq'
      have h₁ := (Finset.mem_Icc.mp hq).2
      have h₂ : D + 1 ≤ q := (Finset.mem_Icc.mp hq').1
      omega
    have hs₁ : (∑ q ∈ Icc 1 D, B' q) =
        4 * (∑ q ∈ Icc 1 D, W q) + (D : ℝ) * U := by
      calc
        _ = ∑ q ∈ Icc 1 D, (4 * W q + U) := by
          apply Finset.sum_congr rfl
          intro q hq
          have hqD := (Finset.mem_Icc.mp hq).2
          simp [B', hqD]
        _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum, Nat.card_Icc, nsmul_eq_mul]
    have hs₂ : (∑ q ∈ T, B' q) = ∑ q ∈ T, B q := by
      apply Finset.sum_congr rfl
      intro q hq
      have hh : D + 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hqD : ¬ q ≤ D := by omega
      simp [B', hqD]
    have hW : (∑ q ∈ Icc 1 D, W q) ≤ L * ∑ q ∈ T, B q :=
      weighted_tail D N B L hB0 hlog
    have hpow : L ^ (A + 1) = L ^ A * L := by rw [Real.rpow_add hL₀, Real.rpow_one]
    have hbase : 0 < L ^ A := Real.rpow_pos_of_pos hL₀ _
    have hscaled : L * (∑ q ∈ T, B q) ≤ (X : ℝ) / L ^ A := calc
      _ ≤ L * ((X : ℝ) / L ^ (A + 1)) := mul_le_mul_of_nonneg_left hsum hL₀.le
      _ = _ := by
        rw [hpow]
        field_simp [hbase.ne', hL₀.ne'] <;> ring
    have htail : (∑ q ∈ T, B q) ≤ (X : ℝ) / L ^ A := by
      apply hsum.trans
      apply div_le_div_of_nonneg_left hx0.le hbase
      rw [hpow]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hL₁ hbase.le
    have hUb : (D : ℝ) * U ≤ (X : ℝ) / L ^ A := by
      have hpow' : L ^ A * L ≤ L ^ b := by
        rw [← hpow]
        exact Real.rpow_le_rpow_of_exponent_le hL₁ (by dsimp [b]; linarith)
      have hmult : (D : ℝ) * (L ^ A * L) ≤ t :=
        (le_div_iff₀ (mul_pos hbase hL₀)).mp
          (hD.trans (div_le_div_of_nonneg_left ht (mul_pos hbase hL₀) hpow'))
      apply (le_div_iff₀ hbase).mpr
      change (D : ℝ) * (t * L) * L ^ A ≤ (X : ℝ)
      calc
        _ = t * ((D : ℝ) * (L ^ A * L)) := by ring
        _ ≤ t * t := mul_le_mul_of_nonneg_left hmult ht
        _ = (X : ℝ) := by simpa only [pow_two] using ht2
    rw [← hu, Finset.sum_union hdj, hs₁, hs₂]
    have hh := hW.trans hscaled
    calc
      _ ≤ 6 * ((X : ℝ) / L ^ A) := by linarith only [hh, hUb, htail]
      _ = _ := by ring
