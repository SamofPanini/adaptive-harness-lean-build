import Mathlib
import ResearchSupport.Defs
import Conjectures.Goldbach.FiniteFixedNonunitMangoldt

open Finset
open scoped BigOperators

namespace BvEndpointSplitProof

private noncomputable def mass (X q a : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 X).filter (fun n => n % q = a % q),
    ArithmeticFunction.vonMangoldt n

private noncomputable def err (X q a : ℕ) : ℝ :=
  |mass X q a - (X : ℝ) / (q.totient : ℝ)|

private noncomputable def psi (X : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 X, ArithmeticFunction.vonMangoldt n

private lemma mangoldt_nonneg (n : ℕ) : 0 ≤ ArithmeticFunction.vonMangoldt n := by
  first
  | exact ArithmeticFunction.vonMangoldt_nonneg
  | exact ArithmeticFunction.vonMangoldt_nonneg n
  | exact?

private lemma divisor_mass (n : ℕ) (hn : n ≠ 0) :
    (∑ k ∈ n.divisors, ArithmeticFunction.vonMangoldt k) = Real.log (n : ℝ) := by
  first
  | exact ArithmeticFunction.sum_vonMangoldt_eq_log n
  | exact ArithmeticFunction.sum_vonMangoldt_eq_log
  | exact ArithmeticFunction.sum_vonMangoldt_eq_log hn
  | exact ArithmeticFunction.sum_vonMangoldt_eq_log n hn
  | exact ArithmeticFunction.vonMangoldt_sum n
  | exact ArithmeticFunction.vonMangoldt_sum
  | exact ArithmeticFunction.vonMangoldt_sum hn
  | exact ArithmeticFunction.vonMangoldt_sum n hn
  | exact?

private lemma mangoldt_le (n : ℕ) (hn : 0 < n) :
    ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) := by
  rw [← divisor_mass n hn.ne']
  exact Finset.single_le_sum (fun k _ => mangoldt_nonneg k)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩)

private lemma le_of_mul_le {c x y : ℝ} (hc : 0 < c) (h : c * x ≤ c * y) :
    x ≤ y := by
  by_contra! hn
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left hn hc)

private lemma lt_of_mul_lt {c x y : ℝ} (hc : 0 ≤ c) (h : c * x < c * y) :
    x < y := by
  by_contra! hn
  exact (not_le_of_gt h) (mul_le_mul_of_nonneg_left hn hc)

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
  · intro j _ hj
    simp [Ne.symm hj]
  · intro hj
    exact (hj (hf i hi)).elim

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
      have hu' : f u = b := (Finset.mem_filter.mp hu).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hu', hv]
      group
    · intro u _ w _ he
      exact mul_right_cancel he
    · intro w hw
      have hw' : f w = a := (Finset.mem_filter.mp hw).2
      refine ⟨w * v⁻¹, ?_, by group⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, map_inv, hw', hv]
      group
  have hs := sum_fibers (univ : Finset G) (univ : Finset H) f
    (fun _ => (1 : ℕ)) (by simp)
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, hc, Finset.card_univ] using hs.symm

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
  | exact (ZMod.isUnit_iff_coprime m n).mp h
  | exact (ZMod.isUnit_iff_coprime n).mp h
  | exact ZMod.coprime_of_isUnit_natCast h
  | exact?

private lemma mul_le_div_iff {d k N : ℕ} (hd : 0 < d) :
    d * k ≤ N ↔ k ≤ N / d := by
  rw [Nat.mul_comm d k]
  exact (Nat.le_div_iff_mul_le hd).symm

private lemma interval_card (n : ℕ) : (Icc 1 n).card = n := by
  rw [Nat.card_Icc]
  omega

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
      have h : r u < d * k := ZMod.val_lt (u : ZMod m)
      apply lt_of_not_ge
      intro hku
      exact (not_le_of_gt h) ((mul_le_div_iff hd).2 hku)
    have himage : F.image g ⊆ range k := by
      intro j hj
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (hlt u)
    have hce : F.card = (F.image g).card := by
      refine Finset.card_bij (fun u _ => g u) ?_ ?_ ?_
      · intro u hu
        exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
      · intro u hu v hv he
        have hmod := (hrmod u hu).trans (hrmod v hv).symm
        have hru := Nat.mod_add_div (r u) d
        have hrv := Nat.mod_add_div (r v) d
        change r u / d = r v / d at he
        rw [hmod, he] at hru
        exact Units.ext (val_inj (hru.symm.trans hrv))
      · intro j hj
        exact Finset.mem_image.mp hj
    rw [hce]
    simpa using Finset.card_le_card himage
  have htot : m.totient = d.totient * F.card := by
    have hh := uniform_fiber f hf u₀
    first
    | simpa only [ZMod.card_units_eq_totient, F] using hh
    | simpa only [← Nat.totient_eq_card_units, F] using hh
    | simpa only [Nat.card_units_zmod, F] using hh
  have hmain : (F.card : ℝ) * ((X : ℝ) / (m.totient : ℝ)) =
      (X : ℝ) / (d.totient : ℝ) := by
    have hm' : 0 < m.totient := by
      first | exact Nat.totient_pos.mpr hm | exact Nat.totient_pos.mpr hm.ne' | exact?
    have hd' : 0 < d.totient := by
      first | exact Nat.totient_pos.mpr hd | exact Nat.totient_pos.mpr hd.ne' | exact?
    have hmR : (m.totient : ℝ) ≠ 0 := by exact_mod_cast hm'.ne'
    have hdR : (d.totient : ℝ) ≠ 0 := by exact_mod_cast hd'.ne'
    have htR : (m.totient : ℝ) = (d.totient : ℝ) * (F.card : ℝ) := by
      exact_mod_cast htot
    rw [← mul_div_assoc]
    apply (div_eq_div_iff hmR hdR).2
    rw [htR]
    ring
  let I := (Icc 1 X).filter (fun n => n % d = a % d)
  let good := I.filter (fun n => n.Coprime m)
  let bad := I.filter (fun n => ¬n.Coprime m)
  let lift (n : ℕ) : (ZMod m)ˣ :=
    if h : n.Coprime m then ZMod.unitOfCoprime n h else 1
  have hlift (n : ℕ) (hn : n.Coprime m) : (lift n : ZMod m) = (n : ZMod m) := by
    rw [lift, dif_pos hn] <;> rfl
  have hmaps : ∀ n ∈ good, lift n ∈ F := by
    intro n hn
    have hnI : n ∈ I := (Finset.mem_filter.mp hn).1
    have hnc : n.Coprime m := (Finset.mem_filter.mp hn).2
    have hmod : n % d = a % d := (Finset.mem_filter.mp hnI).2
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
      have hnI : n ∈ I := (Finset.mem_filter.mp hng).1
      have hnc : n.Coprime m := (Finset.mem_filter.mp hng).2
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hnI).1, ?_⟩
      have hv := congrArg (fun z : (ZMod m)ˣ => (z : ZMod m)) he
      have h := (hlift n hnc).symm.trans (hv.trans (hr u).symm)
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
    rw [← sum_fibers good F lift (fun n => ArithmeticFunction.vonMangoldt n) hmaps]
    apply Finset.sum_congr rfl
    intro u hu
    rw [hclass u hu]
    rfl
  have hsplit : mass X d a = (∑ n ∈ good, ArithmeticFunction.vonMangoldt n) +
      ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n := by
    change (∑ n ∈ I, ArithmeticFunction.vonMangoldt n) = _
    simp only [good, bad, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : n.Coprime m <;> simp [h]
  have hb0 : 0 ≤ ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg (fun n _ => mangoldt_nonneg n)
  have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hbad : (∑ n ∈ bad, ArithmeticFunction.vonMangoldt n) ≤
      (m : ℝ) * Real.log (X : ℝ) := by
    have hs : bad ⊆ (range (X + 1)).filter (fun n => ¬n.Coprime m) := by
      intro n hn
      have hi : n ∈ I := (Finset.mem_filter.mp hn).1
      have hnc : ¬n.Coprime m := (Finset.mem_filter.mp hn).2
      have hnX := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hnX), hnc⟩
    have hpc : m.primeFactors.card ≤ m := by
      have hs' : m.primeFactors ⊆ Icc 1 m := by
        intro p hp
        have hpp : p.Prime := by
          first | exact (Nat.mem_primeFactors.mp hp).1 | exact?
        have hpd : p ∣ m := by
          first
          | exact (Nat.mem_primeFactors.mp hp).2.1
          | exact (Nat.mem_primeFactors.mp hp).2
          | exact?
        exact Finset.mem_Icc.mpr ⟨hpp.pos, Nat.le_of_dvd hm hpd⟩
      exact (Finset.card_le_card hs').trans_eq (interval_card m)
    calc
      _ ≤ ∑ n ∈ (range (X + 1)).filter (fun n => ¬n.Coprime m),
          ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => mangoldt_nonneg n)
      _ ≤ (m.primeFactors.card : ℝ) * Real.log (X : ℝ) :=
        Conjectures.Goldbach.FiniteFixedNonunitMangoldt m X hm hX
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hpc) hlog
  have hbound' (u : (ZMod m)ˣ) :
      |mass X m (r u) - (X : ℝ) / (m.totient : ℝ)| ≤ B :=
    hbound (r u) (hrc u)
  have hupper := Finset.sum_le_sum (s := F) (fun u _ => (abs_le.mp (hbound' u)).2)
  have hlower := Finset.sum_le_sum (s := F) (fun u _ => (abs_le.mp (hbound' u)).1)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hmain, hgood,
    mul_neg] at hupper hlower
  have hKB : (F.card : ℝ) * B ≤ (k : ℝ) * B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB
  have hloss : 0 ≤ (m : ℝ) * Real.log (X : ℝ) := mul_nonneg (Nat.cast_nonneg _) hlog
  constructor
  · linarith only [hlower, hsplit, hb0, hKB]
  · change |mass X d a - (X : ℝ) / (d.totient : ℝ)| ≤
      (k : ℝ) * B + (m : ℝ) * Real.log (X : ℝ)
    apply abs_le.mpr
    constructor <;> linarith only [hlower, hupper, hsplit, hb0, hbad, hKB, hloss]

private lemma half_sq (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = x := by
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hx]

private lemma floor_cut_bound {t L b : ℝ} (ht : 0 ≤ t) (hL : 0 < L) :
    (⌊t * L ^ (-b)⌋₊ : ℝ) ≤ t / L ^ b := by
  have h := Nat.floor_le (mul_nonneg ht (Real.rpow_nonneg hL.le (-b)))
  simpa only [Real.rpow_neg hL.le, div_eq_mul_inv] using h

private lemma floor_order {D : ℕ} {t : ℝ} (h : (D : ℝ) ≤ t) : D ≤ ⌊t⌋₊ := by
  apply le_of_not_gt
  intro hn
  have hc : ((⌊t⌋₊ + 1 : ℕ) : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hn)
  simp only [Nat.cast_add, Nat.cast_one] at hc
  exact (not_lt_of_ge (hc.trans h)) (Nat.lt_floor_add_one t)

private lemma interval_split {D N : ℕ} (hDN : D ≤ N) :
    Icc 1 D ∪ Icc (D + 1) N = Icc 1 N := by
  ext q
  simp only [Finset.mem_union, Finset.mem_Icc]
  omega

private lemma interval_disjoint (D N : ℕ) :
    Disjoint (Icc 1 D) (Icc (D + 1) N) := by
  rw [Finset.disjoint_left]
  intro q hq hq'
  have h₁ := (Finset.mem_Icc.mp hq).2
  have h₂ := (Finset.mem_Icc.mp hq').1
  omega

private lemma weighted_tail (D N : ℕ) (B : ℕ → ℝ) (L : ℝ)
    (hB : ∀ m ∈ Icc (D + 1) N, 0 ≤ B m)
    (hL : ∀ m ∈ Icc (D + 1) N, Real.log (m : ℝ) ≤ L) :
    (∑ d ∈ Icc 1 D, ∑ k ∈ Icc (D / d + 1) (N / d),
      ArithmeticFunction.vonMangoldt k * B (d * k)) ≤
      L * ∑ m ∈ Icc (D + 1) N, B m := by
  classical
  let T := Icc (D + 1) N
  let P := ((Icc 1 D) ×ˢ (Icc 1 N)).filter (fun p : ℕ × ℕ => p.1 * p.2 ∈ T)
  let f (p : ℕ × ℕ) := p.1 * p.2
  let w (p : ℕ × ℕ) := ArithmeticFunction.vonMangoldt p.2 * B (f p)
  have hslice (d : ℕ) (hd : d ∈ Icc 1 D) :
      (Icc 1 N).filter (fun k => d * k ∈ T) = Icc (D / d + 1) (N / d) := by
    have hd' : 0 < d := (Finset.mem_Icc.mp hd).1
    ext k
    simp only [T, Finset.mem_filter, Finset.mem_Icc]
    have h₁ := mul_le_div_iff (d := d) (k := k) (N := D) hd'
    have h₂ := mul_le_div_iff (d := d) (k := k) (N := N) hd'
    have hk : k ≤ d * k := by
      simpa only [one_mul] using Nat.mul_le_mul_right k hd'
    omega
  have hs :
      (∑ d ∈ Icc 1 D, ∑ k ∈ Icc (D / d + 1) (N / d),
        ArithmeticFunction.vonMangoldt k * B (d * k)) = ∑ p ∈ P, w p := by
    simp only [P, Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro d hd
    rw [← hslice d hd, Finset.sum_filter] <;> rfl
  have hf : ∀ p ∈ P, f p ∈ T := fun p hp => (Finset.mem_filter.mp hp).2
  change _ ≤ L * ∑ m ∈ T, B m
  rw [hs, ← sum_fibers P T f w hf, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  let U := P.filter (fun p => f p = m)
  have hm0 : m ≠ 0 := by
    have h := (Finset.mem_Icc.mp hm).1
    omega
  have hi : ∀ p ∈ U, ∀ p' ∈ U, p.2 = p'.2 → p = p' := by
    intro p hp p' hp' he
    have hp₁ : p.1 * p.2 = m := (Finset.mem_filter.mp hp).2
    have hp₂ : p'.1 * p'.2 = m := (Finset.mem_filter.mp hp').2
    have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
    have hprod : p ∈ (Icc 1 D) ×ˢ (Icc 1 N) := (Finset.mem_filter.mp hpP).1
    have hk : 0 < p.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hprod).2).1
    rw [← he] at hp₂
    have he' := hp₁.trans hp₂.symm
    apply Prod.ext _ he
    first
    | exact mul_right_cancel₀ hk.ne' he'
    | exact Nat.eq_of_mul_eq_mul_right hk he'
    | exact?
  have hu : U.image Prod.snd ⊆ m.divisors := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    have h : p.1 * p.2 = m := (Finset.mem_filter.mp hp).2
    exact Nat.mem_divisors.mpr
      ⟨⟨p.1, by simpa only [Nat.mul_comm] using h.symm⟩, hm0⟩
  have hu' : (∑ p ∈ U, ArithmeticFunction.vonMangoldt p.2) ≤ Real.log (m : ℝ) := by
    rw [← divisor_mass m hm0]
    calc
      _ = ∑ k ∈ U.image Prod.snd, ArithmeticFunction.vonMangoldt k := by
        symm
        apply Finset.sum_image
        intro p hp p' hp' he
        exact hi p hp p' hp' he
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hu (fun k _ _ => mangoldt_nonneg k)
  change (∑ p ∈ U, w p) ≤ L * B m
  calc
    _ = ∑ p ∈ U, ArithmeticFunction.vonMangoldt p.2 * B m := by
      apply Finset.sum_congr rfl
      intro p hp
      have he : f p = m := (Finset.mem_filter.mp hp).2
      simp only [w, he]
    _ = (∑ p ∈ U, ArithmeticFunction.vonMangoldt p.2) * B m := by
      rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hu'.trans (hL m hm)) (hB m hm)

private def Tail : Prop :=
  ∀ A : ℝ, 0 < A → ∀ b : ℝ, 0 < b → ∃ B : ℕ → ℝ, ∃ X₀ : ℕ,
    ∀ X ≥ X₀,
      (∀ q ∈ Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ) * Real.log (X : ℝ) ^ (-b)⌋₊ + 1)
        ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊, ∀ a, a.Coprime q → err X q a ≤ B q) ∧
      ∑ q ∈ Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ) * Real.log (X : ℝ) ^ (-b)⌋₊ + 1)
        ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊, B q ≤ (X : ℝ) / Real.log (X : ℝ) ^ A

private lemma low_psi (h : Tail) :
    ∃ P : ℕ, 1 ≤ P ∧ ∀ X ≥ P, (X : ℝ) / 2 ≤ psi X := by
  obtain ⟨B, X₀, hB⟩ := h 1 zero_lt_one 1 zero_lt_one
  let K : ℝ := max 16 (Real.exp 16)
  let P := max X₀ (⌊K⌋₊ + 1)
  refine ⟨P, (Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_right X₀ _), ?_⟩
  intro X hXP
  have hXX₀ : X₀ ≤ X := (le_max_left X₀ _).trans hXP
  have hlarge : K ≤ (X : ℝ) := by
    have hn : ⌊K⌋₊ + 1 ≤ X := (le_max_right X₀ _).trans hXP
    have hc : ((⌊K⌋₊ + 1 : ℕ) : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hn
    simp only [Nat.cast_add, Nat.cast_one] at hc
    exact (Nat.lt_floor_add_one K).le.trans hc
  let L := Real.log (X : ℝ)
  let t := (X : ℝ) ^ (1 / 2 : ℝ)
  let N := ⌊t⌋₊
  let D := ⌊t * L ^ (-(1 : ℝ))⌋₊
  have hx : (16 : ℝ) ≤ X := (le_max_left _ _).trans hlarge
  have hx₁ : 1 ≤ X := by exact_mod_cast (show (1 : ℝ) ≤ X by linarith only [hx])
  have hL : 16 ≤ L := by
    have hh := Real.log_le_log (Real.exp_pos (16 : ℝ)) ((le_max_right _ _).trans hlarge)
    simpa only [Real.log_exp] using hh
  have hL0 : 0 < L := by linarith only [hL]
  have ht0 : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg X) _
  have ht2 : t ^ 2 = (X : ℝ) := half_sq _ (Nat.cast_nonneg X)
  have ht : 4 ≤ t := by
    by_contra! hh
    have hp := mul_pos (show 0 < 4 - t by linarith only [hh])
      (show 0 < 4 + t by linarith only [ht0])
    nlinarith only [hp, hx, ht2]
  have hd : (D : ℝ) ≤ t / 16 := by
    have hh : (D : ℝ) ≤ t / L ^ (1 : ℝ) := floor_cut_bound ht0 hL0
    rw [Real.rpow_one] at hh
    exact hh.trans (div_le_div_of_nonneg_left ht0 (by norm_num) hL)
  have hn : t < (N : ℝ) + 1 := Nat.lt_floor_add_one t
  have hn' : (N : ℝ) ≤ t := Nat.floor_le ht0
  have hDN : D ≤ N := floor_order (show (D : ℝ) ≤ t by linarith only [hd, ht0])
  have hcount : t / 2 ≤ ((Icc (D + 1) N).card : ℝ) := by
    have hc : (Icc (D + 1) N).card = N - D := by
      rw [Nat.card_Icc]
      omega
    rw [hc, Nat.cast_sub hDN]
    linarith only [ht, hd, hn]
  obtain ⟨hb, hsum⟩ := hB X hXX₀
  change ∀ q ∈ Icc (D + 1) N, ∀ a, a.Coprime q → err X q a ≤ B q at hb
  change (∑ q ∈ Icc (D + 1) N, B q) ≤ (X : ℝ) / L ^ (1 : ℝ) at hsum
  rw [Real.rpow_one] at hsum
  by_contra! hsmall
  have heach (q : ℕ) (hq : q ∈ Icc (D + 1) N) : (X : ℝ) / 2 ≤ t * B q := by
    have hq0 : 0 < q := by
      have h := (Finset.mem_Icc.mp hq).1
      omega
    have hb0 : 0 ≤ B q := (abs_nonneg _).trans (hb q hq 1 (by simp))
    have hh := (lift_bound X 1 q 0 hx₁ (by decide) hq0 (by simp) (B q) hb0
      (by simpa only [one_mul] using hb q hq)).1
    have hmass : mass X 1 0 = psi X := by simp [mass, psi]
    rw [hmass] at hh
    simp only [Nat.totient_one, Nat.cast_one, div_one] at hh
    have hqN : (q : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2
    exact (show (X : ℝ) / 2 ≤ (q : ℝ) * B q by linarith only [hh, hsmall]).trans
      (mul_le_mul_of_nonneg_right (hqN.trans hn') hb0)
  have hh := Finset.sum_le_sum (s := Icc (D + 1) N) heach
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hh
  have hx0 : 0 ≤ (X : ℝ) := Nat.cast_nonneg X
  have hdiv : (X : ℝ) / L ≤ (X : ℝ) / 16 :=
    div_le_div_of_nonneg_left hx0 (by norm_num) hL
  have hlow := mul_le_mul_of_nonneg_right hcount
    (div_nonneg hx0 (by norm_num : (0 : ℝ) ≤ 2))
  have hhigh := mul_le_mul_of_nonneg_left (hsum.trans hdiv) ht0
  have hchain := hlow.trans (hh.trans hhigh)
  have hp := mul_pos (show 0 < t by linarith only [ht])
    (show 0 < (X : ℝ) by linarith only [hx])
  nlinarith only [hchain, hp]

end BvEndpointSplitProof

open BvEndpointSplitProof in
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
  change Tail at h
  obtain ⟨P, hP, hpsi⟩ := low_psi h
  let b := A + 2
  obtain ⟨B, X₀, hB⟩ := h (A + 1) (by linarith) b (by dsimp [b]; linarith)
  refine ⟨6, by norm_num, max (X₀ : ℝ) (Real.exp ((P : ℝ) + 16)), ?_⟩
  intro X hX
  have hXX₀ : X₀ ≤ X := Nat.cast_le.mp ((le_max_left _ _).trans hX)
  let L := Real.log (X : ℝ)
  let t := (X : ℝ) ^ (1 / 2 : ℝ)
  let N := ⌊t⌋₊
  let D := ⌊t * L ^ (-b)⌋₊
  let T := Icc (D + 1) N
  have hxexp : Real.exp ((P : ℝ) + 16) ≤ (X : ℝ) := (le_max_right _ _).trans hX
  have hx0 : 0 < (X : ℝ) := (Real.exp_pos _).trans_le hxexp
  have hx₁ : 1 ≤ X := by
    exact Nat.succ_le_of_lt (by exact_mod_cast hx0)
  have hx₁R : (1 : ℝ) ≤ X := by exact_mod_cast hx₁
  have hL : (P : ℝ) + 16 ≤ L := by
    have hh := Real.log_le_log (Real.exp_pos ((P : ℝ) + 16)) hxexp
    simpa only [Real.log_exp] using hh
  have hL₈ : 8 ≤ L := by linarith only [hL, Nat.cast_nonneg (α := ℝ) P]
  have hL₀ : 0 < L := by linarith only [hL₈]
  have hL₁ : 1 ≤ L := by linarith only [hL₈]
  have ht : 0 ≤ t := Real.rpow_nonneg hx0.le _
  have ht2 : t ^ 2 = (X : ℝ) := half_sq _ hx0.le
  have ht₁ : 1 ≤ t := by
    by_contra! hh
    have hp := mul_pos (show 0 < 1 - t by linarith only [hh])
      (show 0 < 1 + t by linarith only [ht])
    nlinarith only [hp, ht2, hx₁R]
  have htX : t ≤ (X : ℝ) := by
    rw [← ht2, pow_two]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ht₁ ht
  have hN : (N : ℝ) ≤ t := Nat.floor_le ht
  have htN : t < (N : ℝ) + 1 := Nat.lt_floor_add_one t
  have hD : (D : ℝ) ≤ t / L ^ b := floor_cut_bound ht hL₀
  have hb2 : L ^ (2 : ℕ) ≤ L ^ b := by
    calc
      L ^ (2 : ℕ) = L ^ (2 : ℝ) := by norm_num
      _ ≤ L ^ b := Real.rpow_le_rpow_of_exponent_le hL₁ (by dsimp [b]; linarith)
  have hLL : L ≤ L ^ (2 : ℕ) := by
    simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hL₁ hL₀.le
  have hD2 : (D : ℝ) ≤ t / L ^ (2 : ℕ) :=
    hD.trans (div_le_div_of_nonneg_left ht (pow_pos hL₀ _) hb2)
  have hDN : D ≤ N := floor_order (hD2.trans (div_le_self ht (hL₁.trans hLL)))
  obtain ⟨hbound, hsum⟩ := hB X hXX₀
  change (∀ m ∈ T, ∀ a, a.Coprime m → err X m a ≤ B m) at hbound
  change (∑ m ∈ T, B m) ≤ (X : ℝ) / L ^ (A + 1) at hsum
  have hB0 (m : ℕ) (hm : m ∈ T) : 0 ≤ B m :=
    (abs_nonneg _).trans (hbound m hm 1 (by simp))
  have hlog (m : ℕ) (hm : m ∈ T) : Real.log (m : ℝ) ≤ L := by
    have hm0 : 0 < m := by
      have hh := (Finset.mem_Icc.mp hm).1
      omega
    have hmN : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2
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
      apply Finset.mem_Icc.mpr
      constructor
      · apply Nat.succ_le_of_lt
        exact lt_of_not_ge (fun hle => (Nat.not_succ_le_self M)
          (hkl.trans ((mul_le_div_iff hd0).1 hle)))
      · exact (mul_le_div_iff hd0).2 hku
    have hdiv : N < d * (Y + 1) := calc
      N = N % d + d * Y := (Nat.mod_add_div N d).symm
      _ < d + d * Y := Nat.add_lt_add_right (Nat.mod_lt N hd0) _
      _ = d * (Y + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    have htY : t < (d : ℝ) * ((Y : ℝ) + 1) := by
      have hh : ((N + 1 : ℕ) : ℝ) ≤ ((d * (Y + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.succ_le_of_lt hdiv)
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hh
      exact htN.trans_le hh
    have hdR : (0 : ℝ) < d := by
      exact_mod_cast (show 0 < d from hd0)
    have hdDR : (d : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hdD
    have hdt : (d : ℝ) * L ^ 2 ≤ t :=
      (le_div_iff₀ (pow_pos hL₀ 2)).mp (hdDR.trans hD2)
    have hYlarge : L ^ 2 < (Y : ℝ) + 1 :=
      lt_of_mul_lt hdR.le (hdt.trans_lt htY)
    have hY : P ≤ Y := by
      apply le_of_not_gt
      intro hh
      have hn' : ((Y + 1 : ℕ) : ℝ) ≤ (P : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hh)
      simp only [Nat.cast_add, Nat.cast_one] at hn'
      have hPL : (P : ℝ) ≤ L := by linarith only [hL]
      exact (not_lt_of_ge (hn'.trans (hPL.trans hLL))) hYlarge
    have hMDnat : d * M ≤ D := (mul_le_div_iff hd0).2 le_rfl
    have hYM : M ≤ Y := (mul_le_div_iff hd0).1 (hMDnat.trans hDN)
    have hMD : (d : ℝ) * (M : ℝ) ≤ (D : ℝ) := by
      simpa only [Nat.cast_mul] using (Nat.cast_le.mpr hMDnat :
        ((d * M : ℕ) : ℝ) ≤ (D : ℝ))
    have hY₁ : (1 : ℝ) ≤ Y := by
      have hy := hP.trans hY
      exact_mod_cast hy
    have hML : (M : ℝ) * L ≤ (Y : ℝ) / 4 := by
      have hMD' : (d : ℝ) * (M : ℝ) * L ^ 2 ≤ t :=
        (le_div_iff₀ (pow_pos hL₀ 2)).mp (hMD.trans hD2)
      have hMY : (M : ℝ) * L ^ 2 < (Y : ℝ) + 1 := by
        apply lt_of_mul_lt hdR.le
        simpa only [mul_assoc] using hMD'.trans_lt htY
      have hmL : 0 ≤ (M : ℝ) * L := mul_nonneg (Nat.cast_nonneg M) hL₀.le
      have hh : (M : ℝ) * L * 8 ≤ (M : ℝ) * L ^ 2 := by
        simpa only [pow_two, ← mul_assoc] using mul_le_mul_of_nonneg_left hL₈ hmL
      nlinarith only [hh, hMY, hY₁]
    have hpsiM : psi M ≤ (M : ℝ) * L := by
      have hMN : M ≤ N := hYM.trans (Nat.div_le_self _ _)
      have hNX : N ≤ X := Nat.cast_le.mp (hN.trans htX)
      have hMX := hMN.trans hNX
      calc
        psi M ≤ ∑ n ∈ Icc 1 M, L := by
          apply Finset.sum_le_sum
          intro n hn
          obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hn
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn1)
          exact (mangoldt_le n hn1).trans (Real.log_le_log hn0 (Nat.cast_le.mpr (hnM.trans hMX)))
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, interval_card]
    let S := ∑ k ∈ J, ArithmeticFunction.vonMangoldt k
    have hsplit : psi Y = psi M + S := by
      change (∑ k ∈ Icc 1 Y, ArithmeticFunction.vonMangoldt k) =
        (∑ k ∈ Icc 1 M, ArithmeticFunction.vonMangoldt k) +
          ∑ k ∈ Icc (M + 1) Y, ArithmeticFunction.vonMangoldt k
      rw [← interval_split hYM, Finset.sum_union (interval_disjoint M Y)]
    have hS : (Y : ℝ) / 4 ≤ S := by linarith only [hpsi Y hY, hpsiM, hsplit, hML]
    have hS0 : 0 < S := by linarith only [hS, hY₁]
    have hkbound (k : ℕ) (hk : k ∈ J) : err X d a ≤ (Y : ℝ) * B (d * k) + U := by
      have hmem := hm k hk
      have hkl : M + 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk0 : 0 < k := (Nat.succ_pos M).trans_le hkl
      have hkY : (k : ℝ) ≤ (Y : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2
      have hmN : ((d * k : ℕ) : ℝ) ≤ (N : ℝ) :=
        Nat.cast_le.mpr (Finset.mem_Icc.mp hmem).2
      exact (lift_bound X d k a hx₁ hd0 hk0 ha (B (d * k)) (hB0 _ hmem)
        (hbound _ hmem)).2.trans
        (add_le_add (mul_le_mul_of_nonneg_right hkY (hB0 _ hmem))
          (mul_le_mul_of_nonneg_right (hmN.trans hN) hL₀.le))
    have hmul : S * err X d a ≤ (Y : ℝ) * W d + S * U := by
      change (∑ k ∈ J, ArithmeticFunction.vonMangoldt k) * err X d a ≤
        (Y : ℝ) * (∑ k ∈ J, ArithmeticFunction.vonMangoldt k * B (d * k)) +
          (∑ k ∈ J, ArithmeticFunction.vonMangoldt k) * U
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k hk
      calc
        _ ≤ ArithmeticFunction.vonMangoldt k * ((Y : ℝ) * B (d * k) + U) :=
          mul_le_mul_of_nonneg_left (hkbound k hk) (mangoldt_nonneg k)
        _ = _ := by ring
    have hW : 0 ≤ W d :=
      Finset.sum_nonneg (fun k hk => mul_nonneg (mangoldt_nonneg k) (hB0 _ (hm k hk)))
    apply le_of_mul_le hS0
    have hw := mul_le_mul_of_nonneg_right
      (show (Y : ℝ) ≤ 4 * S by linarith only [hS]) hW
    calc
      _ ≤ (Y : ℝ) * W d + S * U := hmul
      _ ≤ (4 * S) * W d + S * U := add_le_add_right hw _
      _ = _ := by ring
  let B' (q : ℕ) := if q ≤ D then 4 * W q + U else B q
  refine ⟨B', ?_, ?_⟩
  · intro q hq a ha
    change err X q a ≤ B' q
    obtain ⟨hq1, hqN⟩ := Finset.mem_Icc.mp hq
    by_cases hqD : q ≤ D
    · simpa only [B', if_pos hqD] using hsmall q (Finset.mem_Icc.mpr ⟨hq1, hqD⟩) a ha
    · have hqT : q ∈ T := Finset.mem_Icc.mpr
        ⟨Nat.succ_le_of_lt (lt_of_not_ge hqD), hqN⟩
      simpa only [B', if_neg hqD] using hbound q hqT a ha
  · change (∑ q ∈ Icc 1 N, B' q) ≤ 6 * (X : ℝ) / L ^ A
    have hs₁ : (∑ q ∈ Icc 1 D, B' q) = 4 * (∑ q ∈ Icc 1 D, W q) + (D : ℝ) * U := by
      calc
        _ = ∑ q ∈ Icc 1 D, (4 * W q + U) := by
          apply Finset.sum_congr rfl
          intro q hq
          simp only [B', if_pos (Finset.mem_Icc.mp hq).2]
        _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
            nsmul_eq_mul, interval_card]
    have hs₂ : (∑ q ∈ T, B' q) = ∑ q ∈ T, B q := by
      apply Finset.sum_congr rfl
      intro q hq
      have hh : D + 1 ≤ q := (Finset.mem_Icc.mp hq).1
      simp only [B', if_neg (show ¬q ≤ D by omega)]
    have hW : (∑ q ∈ Icc 1 D, W q) ≤ L * ∑ q ∈ T, B q :=
      weighted_tail D N B L hB0 hlog
    have hpow : L ^ (A + 1) = L ^ A * L := by rw [Real.rpow_add hL₀, Real.rpow_one]
    have hbase : 0 < L ^ A := Real.rpow_pos_of_pos hL₀ _
    have hscaled : L * (∑ q ∈ T, B q) ≤ (X : ℝ) / L ^ A := calc
      _ ≤ L * ((X : ℝ) / L ^ (A + 1)) := mul_le_mul_of_nonneg_left hsum hL₀.le
      _ = _ := by rw [hpow]; field_simp [ne_of_gt hL₀, ne_of_gt hbase] <;> ring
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
    rw [← interval_split hDN, Finset.sum_union (interval_disjoint D N)]
    change (∑ q ∈ Icc 1 D, B' q) + (∑ q ∈ T, B' q) ≤ _
    rw [hs₁, hs₂, mul_div_assoc]
    have hh := hW.trans hscaled
    linarith only [hh, hUb, htail]
