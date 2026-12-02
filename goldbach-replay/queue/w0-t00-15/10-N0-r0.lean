import Mathlib
import ResearchSupport.Defs

open scoped BigOperators
open Filter

namespace Conjectures.Goldbach

private noncomputable def Λ (n : ℕ) : ℝ :=
  (ArithmeticFunction.vonMangoldt : ℕ → ℝ) n

private theorem Λ_nonneg (n : ℕ) : 0 ≤ Λ n := by
  unfold Λ
  exact ArithmeticFunction.vonMangoldt_nonneg

private theorem Λ_le_log (n : ℕ) : Λ n ≤ Real.log n := by
  unfold Λ
  exact ArithmeticFunction.vonMangoldt_le_log

private theorem sum_Λ_divisors (n : ℕ) :
    ∑ k ∈ n.divisors, Λ k = Real.log n := by
  unfold Λ
  first
  | exact ArithmeticFunction.vonMangoldt_sum n
  | exact ArithmeticFunction.vonMangoldt_sum
  | exact?

private theorem prime_power_of_Λ_ne_zero {n : ℕ} (hn : Λ n ≠ 0) :
    ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p ^ e = n := by
  have hp : IsPrimePow n := by
    unfold Λ at hn
    first
    | exact ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn
    | exact?
  first
  | exact isPrimePow_nat_iff.mp hp
  | exact?
  | obtain ⟨p, e, hp, he, hpe⟩ := hp
    exact ⟨p, e, Nat.prime_iff.mp hp, he, hpe⟩

private theorem sum_multiples (f : ℕ → ℝ) (d N : ℕ) (hd : 0 < d) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => d ∣ n), f n) =
      ∑ j ∈ Finset.Icc 1 (N / d), f (d * j) := by
  symm
  refine Finset.sum_bij (fun j _ => d * j) ?_ ?_ ?_ ?_
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj, hjN⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right d j⟩
    · exact Nat.succ_le_of_lt (Nat.mul_pos hd (by omega))
    · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp hjN
  · intro i hi j hj hij
    exact Nat.eq_of_mul_eq_mul_left hd hij
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn, j, rfl⟩
    rcases Finset.mem_Icc.mp hn with ⟨hn, hnN⟩
    refine ⟨j, Finset.mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hd).mpr ?_⟩, rfl⟩
    · by_contra h
      have : j = 0 := by omega
      simp [this] at hn
    · simpa [Nat.mul_comm] using hnN
  · intro j hj
    rfl

private theorem log_sum_eq (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, Real.log n) =
      ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ) * Λ d := by
  classical
  have hdiv (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      n.divisors = (Finset.Icc 1 N).filter (fun d => d ∣ n) := by
    rcases Finset.mem_Icc.mp hn with ⟨hn, hnN⟩
    have hnpos : 0 < n := by omega
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨h, _⟩
      exact ⟨⟨Nat.succ_le_of_lt (Nat.pos_of_dvd_of_pos h hnpos),
        (Nat.le_of_dvd hnpos h).trans hnN⟩, h⟩
    · rintro ⟨_, h⟩
      exact ⟨h, by omega⟩
  calc
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
          if d ∣ n then Λ d else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [← Finset.sum_filter, ← hdiv n hn, sum_Λ_divisors]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      have hdpos : 0 < d := by have := Finset.mem_Icc.mp hd; omega
      rw [← Finset.sum_filter, sum_multiples _ _ _ hdpos]
      simp [Nat.card_Icc, nsmul_eq_mul]

private theorem log_sum_interval (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, Real.log n) =
      ∑ i ∈ Finset.range N, Real.log (i + 1 : ℕ) := by
  symm
  refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    have := Finset.mem_range.mp hi
    exact Finset.mem_Icc.mpr (by omega)
  · intro i hi j hj h
    omega
  · intro j hj
    have := Finset.mem_Icc.mp hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intros
    rfl

private theorem sum_Λ_lower (N : ℕ) (hN : 2 ≤ N) :
    (N : ℝ) * (Real.log 2 / 3) ≤ ∑ d ∈ Finset.Icc 1 N, Λ d := by
  classical
  let t := N / 2
  let S := fun M : ℕ => ∑ n ∈ Finset.Icc 1 M, Real.log n
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsplit : S (2 * t) - 2 * S t =
      ∑ i ∈ Finset.range t, (Real.log (t + i + 1 : ℕ) - Real.log (i + 1 : ℕ)) := by
    dsimp [S]
    rw [log_sum_interval, log_sum_interval, two_mul, Finset.sum_range_add,
      Finset.sum_sub_distrib]
    simp only [Nat.add_comm t]
    ring
  have hdiff : (t : ℝ) * Real.log 2 ≤ S (2 * t) - 2 * S t := by
    rw [hsplit]
    calc
      _ = ∑ _i ∈ Finset.range t, Real.log 2 := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have hit := Finset.mem_range.mp hi
        have hpos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
        have hh := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 2) hpos)
          (show (2 : ℝ) * ((i + 1 : ℕ) : ℝ) ≤ ((t + i + 1 : ℕ) : ℝ) by
            exact_mod_cast (show 2 * (i + 1) ≤ t + i + 1 by omega))
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hpos)] at hh
        linarith
  have hquot (d : ℕ) (hd : 0 < d) : (2 * t) / d ≤ 2 * (t / d) + 1 := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    have hmod := Nat.mod_add_div t d
    have hlt := Nat.mod_lt t hd
    nlinarith
  have hsub : Finset.Icc 1 t ⊆ Finset.Icc 1 (2 * t) := by
    intro d hd
    have := Finset.mem_Icc.mp hd
    exact Finset.mem_Icc.mpr (by omega)
  have hpad :
      (∑ d ∈ Finset.Icc 1 t, ((t / d : ℕ) : ℝ) * Λ d) =
      ∑ d ∈ Finset.Icc 1 (2 * t), ((t / d : ℕ) : ℝ) * Λ d := by
    apply Finset.sum_subset hsub
    intro d hd hdt
    have hdn := Finset.mem_Icc.mp hd
    have ht : t < d := by
      by_contra! hh
      exact hdt (Finset.mem_Icc.mpr ⟨hdn.1, hh⟩)
    simp [Nat.div_eq_of_lt ht]
  have hupper : S (2 * t) - 2 * S t ≤ ∑ d ∈ Finset.Icc 1 (2 * t), Λ d := by
    dsimp [S]
    rw [log_sum_eq, log_sum_eq, hpad, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro d hd
    have hdpos : 0 < d := by have := Finset.mem_Icc.mp hd; omega
    have hh : (((2 * t) / d : ℕ) : ℝ) ≤ 2 * ((t / d : ℕ) : ℝ) + 1 := by
      exact_mod_cast hquot d hdpos
    nlinarith [mul_nonneg (Λ_nonneg d) (sub_nonneg.mpr hh)]
  have hNt : (N : ℝ) ≤ 3 * (t : ℝ) := by
    exact_mod_cast (show N ≤ 3 * t by dsimp [t]; omega)
  calc
    _ ≤ (t : ℝ) * Real.log 2 := by nlinarith [mul_nonneg hlog.le (sub_nonneg.mpr hNt)]
    _ ≤ ∑ d ∈ Finset.Icc 1 (2 * t), Λ d := hdiff.trans hupper
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        have := Finset.mem_Icc.mp hd
        exact Finset.mem_Icc.mpr (by dsimp [t] at *; omega)
      · exact fun d _ _ => Λ_nonneg d

private noncomputable def progression (X q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a % q), Λ n

private noncomputable def err (X q a : ℕ) : ℝ :=
  |progression X q a - (X : ℝ) / q.totient|

private theorem cast_eq_iff_mod_eq (m : ℕ) [NeZero m] (a b : ℕ) :
    (a : ZMod m) = (b : ZMod m) ↔ a % m = b % m := by
  constructor
  · intro h
    simpa using congrArg ZMod.val h
  · intro h
    apply ZMod.val_injective
    simpa using h

private theorem isUnit_cast_coprime (m n : ℕ) [NeZero m] :
    IsUnit (n : ZMod m) ↔ n.Coprime m := by
  first
  | exact ZMod.isUnit_natCast_iff
  | exact ZMod.isUnit_natCast_iff n m
  | exact?

private theorem lift_bound {X q k a : ℕ} {b : ℝ}
    (hX : 1 ≤ X) (hq : 0 < q) (ha : a.Coprime q) (hk : Λ k ≠ 0)
    (hb : 0 ≤ b) (he : ∀ c, c.Coprime (q * k) → err X (q * k) c ≤ b) :
    err X q a ≤ (k : ℝ) * b + Real.log X ^ 2 / Real.log 2 := by
  classical
  obtain ⟨p, e, hp, hepos, rfl⟩ := prime_power_of_Λ_ne_zero hk
  let k := p ^ e
  let m := q * k
  have hmp : 0 < m := Nat.mul_pos hq (pow_pos hp.pos _)
  letI : NeZero q := ⟨by omega⟩
  letI : NeZero m := ⟨by omega⟩
  have hqm : q ∣ m := dvd_mul_right q k
  let f : (ZMod m)ˣ →* (ZMod q)ˣ := ZMod.unitsMap hqm
  have hsur : Function.Surjective f := by
    dsimp [f]
    first | exact ZMod.unitsMap_surjective hqm | exact?
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime a ha
  let F := fun v : (ZMod q)ˣ =>
    (Finset.univ : Finset (ZMod m)ˣ).filter (fun w => f w = v)
  have hF (v : (ZMod q)ˣ) : (F v).card = (F u).card := by
    obtain ⟨w, hw⟩ := hsur v
    obtain ⟨z, hz⟩ := hsur u
    let g := z * w⁻¹
    have hg : f g = u * v⁻¹ := by simp [g, hw, hz]
    refine Finset.card_bij (fun x _ => g * x) ?_ ?_ ?_
    · intro x hx
      have hx' : f x = v := (Finset.mem_filter.mp hx).2
      simp [F, map_mul, hg, hx', mul_assoc]
    · intro x hx y hy h
      exact mul_left_cancel h
    · intro y hy
      have hy' : f y = u := (Finset.mem_filter.mp hy).2
      refine ⟨g⁻¹ * y, ?_, by simp [mul_assoc]⟩
      simp [F, hg, hy', mul_assoc]
  have hcard : (F u).card * q.totient = m.totient := by
    have hsum : (∑ v : (ZMod q)ˣ, (F v).card) = Fintype.card (ZMod m)ˣ := by
      simp only [F, Finset.card_filter]
      rw [Finset.sum_comm]
      simp
    simpa [hF, nsmul_eq_mul, Nat.mul_comm, ZMod.card_units_eq_totient] using hsum
  have hval (w : (ZMod m)ˣ) :
      (((w : ZMod m).val : ℕ) : ZMod m) = (w : ZMod m) := by
    first | exact ZMod.natCast_zmod_val _ | exact?
  have hred (w : (ZMod m)ˣ) :
      ((f w : (ZMod q)ˣ) : ZMod q) = ((w : ZMod m).val : ℕ) := by
    change ZMod.castHom hqm (ZMod q) (w : ZMod m) = _
    rw [← hval w, map_natCast]
  have hcu : (u : ZMod q) = (a : ZMod q) := by
    first | rfl | simp [u]
  have hcardle : (F u).card ≤ k := by
    have hh : (F u).card ≤ (Finset.range k).card := by
      refine Finset.card_le_card_of_injOn (fun w : (ZMod m)ˣ => (w : ZMod m).val / q) ?_ ?_
      · intro w hw
        have hwlt := ZMod.val_lt (w : ZMod m)
        exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr
          (by simpa [m, Nat.mul_comm] using hwlt))
      · intro w hw z hz h
        have hw' : f w = u := (Finset.mem_filter.mp hw).2
        have hz' : f z = u := (Finset.mem_filter.mp hz).2
        have hm : (w : ZMod m).val % q = (z : ZMod m).val % q := by
          apply (cast_eq_iff_mod_eq q _ _).mp
          rw [← hred, ← hred, hw', hz']
        apply Units.ext
        apply ZMod.val_injective
        have hwdiv := Nat.mod_add_div (w : ZMod m).val q
        have hzdiv := Nat.mod_add_div (z : ZMod m).val q
        rw [hm, h] at hwdiv
        exact hwdiv.symm.trans hzdiv
    simpa using hh
  let P := (Finset.Icc 1 X).filter (fun n => n % q = a % q)
  let G := P.filter (fun n => n.Coprime m)
  let D := P.filter (fun n => ¬ n.Coprime m ∧ Λ n ≠ 0)
  have hpartition : progression X q a = (∑ n ∈ G, Λ n) + ∑ n ∈ D, Λ n := by
    simp only [progression, G, D, ← show P = _ from rfl, Finset.sum_filter,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases h : n.Coprime m <;> by_cases hz : Λ n = 0 <;> simp [h, hz]
  have hgood :
      (∑ w ∈ F u, progression X m (w : ZMod m).val) = ∑ n ∈ G, Λ n := by
    simp only [progression, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp only [G, P, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hnm : n.Coprime m
    · let w : (ZMod m)ˣ := ZMod.unitOfCoprime n hnm
      have hw : (w : ZMod m) = (n : ZMod m) := by first | rfl | simp [w]
      have htest (z : (ZMod m)ˣ) : n % m = (z : ZMod m).val % m ↔ w = z := by
        rw [← cast_eq_iff_mod_eq, hval, ← hw]
        exact Units.ext_iff.symm
      have hfw : f w = u ↔ n % q = a % q := by
        rw [← cast_eq_iff_mod_eq]
        have hmap := hred w
        rw [← hcu]
        change f w = u ↔ (n : ZMod q) = (u : ZMod q)
        have hnred : ((f w : (ZMod q)ˣ) : ZMod q) = (n : ZMod q) := by
          change ZMod.castHom hqm (ZMod q) (w : ZMod m) = _
          rw [hw, map_natCast]
        rw [← hnred]
        exact Units.ext_iff
      simp only [htest, Finset.sum_ite_eq', F, Finset.mem_filter,
        Finset.mem_univ, true_and, hfw, hnm, if_true]
    · have htest (z : (ZMod m)ˣ) : n % m ≠ (z : ZMod m).val % m := by
        intro h
        apply hnm
        apply (isUnit_cast_coprime m n).mp
        rw [(cast_eq_iff_mod_eq m _ _).mpr h, hval]
        exact z.isUnit
      simp [htest, hnm]
  have hmain : (∑ w ∈ F u, (X : ℝ) / m.totient) = (X : ℝ) / q.totient := by
    have hqφ : (q.totient : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Nat.totient_pos.mpr hq))
    have hmφ : (m.totient : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Nat.totient_pos.mpr hmp))
    have hc : ((F u).card : ℝ) * (q.totient : ℝ) = (m.totient : ℝ) := by
      exact_mod_cast hcard
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp
    nlinarith [congrArg (fun v : ℝ => (X : ℝ) * v) hc]
  have hDbound : ∑ n ∈ D, Λ n ≤ Real.log X ^ 2 / Real.log 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    have hpow (n : ℕ) (hn : n ∈ D) : ∃ j : ℕ, 0 < j ∧ p ^ j = n := by
      rcases Finset.mem_filter.mp hn with ⟨hnP, hnmc, hnΛ⟩
      obtain ⟨r, j, hr, hj, rfl⟩ := prime_power_of_Λ_ne_zero hnΛ
      have hnmod := (Finset.mem_filter.mp hnP).2
      have hnqc : (r ^ j).Coprime q := by
        apply (isUnit_cast_coprime q _).mp
        rw [(cast_eq_iff_mod_eq q _ _).mpr hnmod, ← hcu]
        exact u.isUnit
      have hrd : r ∣ p ^ e := by
        by_contra hrd
        have hrk : r.Coprime k := by
          first | exact hr.coprime_iff_not_dvd.mpr hrd | exact?
        have hrkj : (r ^ j).Coprime k := by
          first | exact hrk.pow_left j | exact?
        exact hnmc (hnqc.mul_right hrkj)
      have hrp : r ∣ p := hr.dvd_of_dvd_pow hrd
      have hre : r = p := by
        first | exact (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp | exact?
      exact ⟨j, hj, by rw [hre]⟩
    choose idx hidxpos hidx using hpow
    have hDcard : (D.card : ℝ) ≤ Real.log X / Real.log 2 := by
      let L := ⌊Real.log X / Real.log 2⌋₊
      have hle : D.card ≤ (Finset.Icc 1 L).card := by
        refine Finset.card_le_card_of_injOn
          (fun n => if hn : n ∈ D then idx n hn else 0) ?_ ?_
        · intro n hn
          simp only [dif_pos hn]
          refine Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (hidxpos n hn), ?_⟩
          apply (Nat.le_floor_iff (div_nonneg hlogX hlog2.le)).mpr
          apply (le_div_iff₀ hlog2).mpr
          have hnX := (Finset.mem_Icc.mp
            (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).2
          have hpn : (0 : ℝ) < (p : ℝ) ^ idx n hn := by positivity
          have hh := Real.log_le_log hpn (show (p : ℝ) ^ idx n hn ≤ X by
            exact_mod_cast ((hidx n hn).trans_le hnX))
          rw [Real.log_pow] at hh
          have hlp := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
            (show (2 : ℝ) ≤ p by exact_mod_cast hp.two_le)
          exact (mul_le_mul_of_nonneg_left hlp (by positivity)).trans hh
        · intro n hn n' hn' hj
          simp only [dif_pos hn, dif_pos hn'] at hj
          rw [← hidx n hn, ← hidx n' hn', hj]
      have hcast : (D.card : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast (show D.card ≤ L by simpa [Nat.card_Icc] using hle)
      exact hcast.trans (Nat.floor_le (div_nonneg hlogX hlog2.le))
    calc
      _ ≤ ∑ _n ∈ D, Real.log X := by
        apply Finset.sum_le_sum
        intro n hn
        have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
        exact (Λ_le_log n).trans (Real.log_le_log (by exact_mod_cast
          (show 0 < n by omega)) (by exact_mod_cast hnI.2))
      _ = (D.card : ℝ) * Real.log X := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        calc
          _ ≤ (Real.log X / Real.log 2) * Real.log X :=
            mul_le_mul_of_nonneg_right hDcard hlogX
          _ = _ := by ring
  have hcenter :
      progression X q a - (X : ℝ) / q.totient =
        (∑ w ∈ F u, (progression X m (w : ZMod m).val - (X : ℝ) / m.totient)) +
          ∑ n ∈ D, Λ n := by
    rw [Finset.sum_sub_distrib, hgood, hmain, hpartition]
    ring
  unfold err
  rw [hcenter]
  calc
    _ ≤ |∑ w ∈ F u, (progression X m (w : ZMod m).val - (X : ℝ) / m.totient)| +
        |∑ n ∈ D, Λ n| := abs_add_le ..
    _ ≤ (∑ _w ∈ F u, b) + Real.log X ^ 2 / Real.log 2 := by
      apply add_le_add
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
        intro w hw
        apply he
        exact (isUnit_cast_coprime m _).mp (by rw [hval]; exact w.isUnit)
      · rwa [abs_of_nonneg (Finset.sum_nonneg (fun n _ => Λ_nonneg n))]
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hcardle) hb) _

private theorem BvEndpointSplit_aux
    (h : ∀ A : ℝ, 0 < A → ∀ b : ℝ, 0 < b →
      ∃ B : ℕ → ℝ, ∃ X0 : ℕ, ∀ X ≥ X0,
        (∀ q ∈ Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ) * Real.log (X : ℝ) ^ (-b)⌋₊ + 1)
          ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊, ∀ a, a.Coprime q → err X q a ≤ B q) ∧
        ∑ q ∈ Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ) * Real.log (X : ℝ) ^ (-b)⌋₊ + 1)
          ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊, B q ≤ (X : ℝ) / Real.log (X : ℝ) ^ A) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, ∀ X : ℕ, (X : ℝ) ≥ X0 →
      ∃ B : ℕ → ℝ,
        (∀ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊,
          ∀ a, a.Coprime q → err X q a ≤ B q) ∧
        ∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊, B q ≤
          C * (X : ℝ) / Real.log (X : ℝ) ^ A := by
  classical
  intro A hA
  obtain ⟨B, X₁, hB⟩ := h (A + 2) (by positivity) 2 (by norm_num)
  let c : ℝ := Real.log 2 / 6
  have hc : 0 < c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc1 : c ≤ 1 := by
    have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    dsimp [c]
    linarith
  have hsmall : (fun x : ℝ => Real.log x ^ (A + 2)) =o[atTop]
      (fun x : ℝ => x ^ (1 / 2 : ℝ)) := by
    first
    | exact Real.isLittleO_log_rpow_rpow_atTop (A + 2) (by norm_num)
    | exact?
  have hev : ∀ᶠ x : ℝ in atTop,
      4 ≤ x ∧ (X₁ : ℝ) ≤ x ∧ max 1 (4 / c) ≤ Real.log x ∧
        Real.log x ^ (A + 2) ≤ x ^ (1 / 2 : ℝ) := by
    filter_upwards [eventually_ge_atTop (4 : ℝ), eventually_ge_atTop (X₁ : ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (4 / c))),
      hsmall.bound (show (0 : ℝ) < 1 by norm_num)] with x hx h₁ hl hs
    have hxp : 0 ≤ x := by linarith
    have hlp : 0 ≤ Real.log x := le_trans (by positivity) hl
    exact ⟨hx, h₁, hl, by
      simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hxp _),
        abs_of_nonneg (Real.rpow_nonneg hlp _)] using hs⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 hev
  refine ⟨1 + c⁻¹ + (Real.log 2)⁻¹, by positivity, X₀, ?_⟩
  intro X hX
  obtain ⟨hX4, hX₁, hlog, hsmallX⟩ := hX₀ (X : ℝ) hX
  let x := (X : ℝ)
  let l := Real.log x
  let R := x ^ (1 / 2 : ℝ)
  let N := ⌊R⌋₊
  let M := ⌊R / l ^ 2⌋₊
  let J := Finset.Icc (M + 1) N
  let I := Finset.Icc 1 N
  let D := l ^ 2 / Real.log 2
  have hl : 1 ≤ l := (le_max_left _ _).trans hlog
  have hlp : 0 < l := by linarith
  have hcl : 4 ≤ c * l := by
    have hh : 4 / c ≤ l := (le_max_right _ _).trans hlog
    linarith [(div_le_iff₀ hc).mp hh]
  have hR2 : R ^ 2 = x := by
    dsimp [R]
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ x)]
    norm_num
  have hR : 2 ≤ R := by
    have hr : 0 ≤ R := by positivity
    nlinarith
  have hN : (N : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hNlow : R ≤ 2 * (N : ℝ) := by
    have hh := Nat.lt_floor_add_one R
    change R < (N : ℝ) + 1 at hh
    linarith
  have hM : (M : ℝ) ≤ R / l ^ 2 := Nat.floor_le (by positivity)
  have hJI : J ⊆ I := by
    intro q hq
    have := Finset.mem_Icc.mp hq
    exact Finset.mem_Icc.mpr (by omega)
  have heq : R * l ^ (-(2 : ℝ)) = R / l ^ 2 := by
    rw [Real.rpow_neg hlp.le, div_eq_mul_inv]
    norm_num [Real.rpow_natCast]
  obtain ⟨hpoint, hsum⟩ := hB X (by exact_mod_cast hX₁)
  change (∀ q ∈ Finset.Icc (⌊R * l ^ (-(2 : ℝ))⌋₊ + 1) N,
    ∀ a, a.Coprime q → err X q a ≤ B q) at hpoint
  change ∑ q ∈ Finset.Icc (⌊R * l ^ (-(2 : ℝ))⌋₊ + 1) N, B q ≤
    x / l ^ (A + 2) at hsum
  rw [heq, ← show M = _ from rfl] at hpoint hsum
  have hBn (m : ℕ) (hm : m ∈ J) : 0 ≤ B m :=
    (abs_nonneg _).trans (hpoint m hm 1 (by simp))
  let T := fun q : ℕ => ∑ k ∈ I, if q * k ∈ J then Λ k * B (q * k) else 0
  have hTn (q : ℕ) : 0 ≤ T q := by
    apply Finset.sum_nonneg
    intro k hk
    split_ifs with h
    · exact mul_nonneg (Λ_nonneg _) (hBn _ h)
    · rfl
  let W := fun q : ℕ => (if q ∈ J then B q else 0) + c⁻¹ * T q + D
  refine ⟨W, ?_, ?_⟩
  · intro q hq a ha
    have hqI := Finset.mem_Icc.mp hq
    have hqp : 0 < q := by omega
    by_cases hj : q ∈ J
    · simpa only [W, if_pos hj] using
        (hpoint q hj a ha).trans (by
          have := mul_nonneg (inv_nonneg.mpr hc.le) (hTn q)
          have : 0 ≤ D := by positivity
          linarith : B q ≤ B q + c⁻¹ * T q + D)
    · have hqM : q ≤ M := by
        by_contra! hh
        exact hj (Finset.mem_Icc.mpr ⟨by omega, hqI.2⟩)
      let Y := N / q
      let L := M / q
      have hL1 : 1 ≤ L := (Nat.le_div_iff_mul_le hqp).mpr (by simpa using hqM)
      have hY1 : 1 ≤ Y := (Nat.le_div_iff_mul_le hqp).mpr (by simpa using hqI.2)
      have hdq : q * L ≤ M := by
        simpa [L, Nat.mul_comm] using Nat.div_mul_le_self M q
      have hdY : N < q * (Y + 1) := by
        simpa [Y, Nat.mul_comm] using
          (Nat.div_lt_iff_lt_mul hqp).mp (show N / q < N / q + 1 by omega)
      have hdY' : (N : ℝ) ≤ 2 * (q : ℝ) * Y := by
        have hh : (N : ℝ) < (q : ℝ) * ((Y : ℝ) + 1) := by exact_mod_cast hdY
        have hy : (1 : ℝ) ≤ Y := by exact_mod_cast hY1
        nlinarith
      have hLY : (L : ℝ) * l ≤ c * Y := by
        have hqL : (q : ℝ) * L ≤ M := by exact_mod_cast hdq
        have hh : (q : ℝ) * L * l ^ 2 ≤ 4 * ((q : ℝ) * Y) := by
          calc
            _ ≤ R := by
              apply (le_div_iff₀ (by positivity : 0 < l ^ 2)).mp
              exact hqL.trans hM
            _ ≤ _ := by linarith
        have hqpos : (0 : ℝ) < q := by exact_mod_cast hqp
        apply (le_of_mul_le_mul_left ?_ (show 0 < (q : ℝ) * l by positivity))
        calc
          _ = (q : ℝ) * L * l ^ 2 := by ring
          _ ≤ 4 * ((q : ℝ) * Y) := hh
          _ ≤ _ := by
            calc
              _ ≤ (c * l) * ((q : ℝ) * Y) := by gcongr
              _ = _ := by ring
      have hY2 : 2 ≤ Y := by
        by_contra! hh
        have hy : Y = 1 := by omega
        have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
        rw [hy, Nat.cast_one] at hLY
        nlinarith [mul_nonneg (sub_nonneg.mpr hLr) hlp.le]
      let K := Finset.Icc (L + 1) Y
      have hKmem (k : ℕ) : k ∈ K ↔ k ∈ I ∧ q * k ∈ J := by
        have hle (U : ℕ) : k ≤ U / q ↔ q * k ≤ U := by
          simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hqp (x := k) (y := U))
        have hmul : k ≤ q * k := by
          simpa using Nat.mul_le_mul_right k (show 1 ≤ q by omega)
        simp only [K, I, J, Finset.mem_Icc, L, Y]
        have h₁ := hle M
        have h₂ := hle N
        omega
      have hKsum : c * (Y : ℝ) ≤ ∑ k ∈ K, Λ k := by
        have hsplit : Finset.Icc 1 Y =
            ((Finset.Icc 1 Y).filter (fun k => k ≤ L)) ∪ K := by
          ext k
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, K]
          omega
        have hd : Disjoint ((Finset.Icc 1 Y).filter (fun k => k ≤ L)) K := by
          apply Finset.disjoint_left.mpr
          intro k hk hk'
          have := (Finset.mem_filter.mp hk).2
          have := (Finset.mem_Icc.mp hk').1
          omega
        have hshort : ∑ k ∈ (Finset.Icc 1 Y).filter (fun k => k ≤ L), Λ k ≤
            (L : ℝ) * l := by
          have hYX : Y ≤ X := by
            have hn : (N : ℝ) ≤ x := by nlinarith
            exact (Nat.div_le_self N q).trans (by exact_mod_cast hn)
          calc
            _ ≤ ∑ k ∈ Finset.Icc 1 L, Λ k := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro k hk
                exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp
                  (Finset.mem_filter.mp hk).1).1, (Finset.mem_filter.mp hk).2⟩
              · exact fun k _ _ => Λ_nonneg k
            _ ≤ ∑ _k ∈ Finset.Icc 1 L, l := by
              apply Finset.sum_le_sum
              intro k hk
              have hki := Finset.mem_Icc.mp hk
              have hLM : L ≤ X := by
                have hm : (M : ℝ) ≤ x := by
                  have hrx : R ≤ x := by nlinarith
                  apply hM.trans
                  exact (div_le_iff₀ (by positivity : 0 < l ^ 2)).mpr
                    (hrx.trans (by nlinarith))
                exact (Nat.div_le_self M q).trans (by exact_mod_cast hm)
              exact (Λ_le_log k).trans (Real.log_le_log (by exact_mod_cast
                (show 0 < k by omega)) (by exact_mod_cast hki.2.trans hLM))
            _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]
        have hh := sum_Λ_lower Y hY2
        rw [hsplit, Finset.sum_union hd] at hh
        dsimp [c] at hLY ⊢
        linarith
      have hrow : c ≤ ∑ k ∈ K, Λ k / (k : ℝ) := by
        have hyp : 0 < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
        apply (le_div_iff₀ hyp).mpr at hKsum
        calc
          _ ≤ (∑ k ∈ K, Λ k) / (Y : ℝ) := hKsum
          _ = ∑ k ∈ K, Λ k / (Y : ℝ) := by rw [Finset.sum_div]
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro k hk
            have hki := Finset.mem_Icc.mp hk
            exact div_le_div_of_nonneg_left (Λ_nonneg k)
              (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast hki.2)
      have hweighted : (err X q a - D) * (∑ k ∈ K, Λ k / (k : ℝ)) ≤ T q := by
        rw [Finset.mul_sum]
        have ht : T q = ∑ k ∈ K, Λ k * B (q * k) := by
          dsimp [T]
          rw [← Finset.sum_filter]
          congr 1
          ext k
          exact (hKmem k).symm
        rw [ht]
        apply Finset.sum_le_sum
        intro k hk
        by_cases hΛ : Λ k = 0
        · simp [hΛ]
        · have hkJ := ((hKmem k).mp hk).2
          have hkp : 0 < (k : ℝ) := by
            have := Finset.mem_Icc.mp hk
            exact_mod_cast (show 0 < k by omega)
          have hh := lift_bound (by exact_mod_cast (show (1 : ℝ) ≤ X by linarith))
            hqp ha hΛ (hBn _ hkJ) (hpoint _ hkJ)
          have hdiv : (err X q a - D) / (k : ℝ) ≤ B (q * k) := by
            apply (div_le_iff₀ hkp).mpr
            dsimp [D, l, x] at *
            linarith
          calc
            _ = Λ k * ((err X q a - D) / (k : ℝ)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hdiv (Λ_nonneg k)
      have hfinal : err X q a ≤ c⁻¹ * T q + D := by
        by_cases hE : err X q a ≤ D
        · linarith [mul_nonneg (inv_nonneg.mpr hc.le) (hTn q)]
        · have hh : (err X q a - D) * c ≤ T q :=
            (mul_le_mul_of_nonneg_left hrow (by linarith)).trans hweighted
          have := (le_div_iff₀ hc).mpr hh
          rw [div_eq_mul_inv, mul_comm (T q)] at this
          linarith
      simpa [W, hj] using hfinal
  · have hTsum : ∑ q ∈ I, T q = ∑ m ∈ J, Real.log m * B m := by
      dsimp [T]
      rw [Finset.sum_comm]
      have hchange (k : ℕ) (hk : k ∈ I) :
          (∑ q ∈ I, if q * k ∈ J then Λ k * B (q * k) else 0) =
            ∑ m ∈ J, if k ∣ m then Λ k * B m else 0 := by
        have hkp : 0 < k := by have := Finset.mem_Icc.mp hk; omega
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_bij (fun q _ => q * k) ?_ ?_ ?_ ?_
        · intro q hq
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).2,
            by simp [Nat.mul_comm]⟩
        · intro q hq r hr hh
          exact Nat.eq_of_mul_eq_mul_right hkp hh
        · intro m hm
          obtain ⟨hmJ, j, rfl⟩ := Finset.mem_filter.mp hm
          have hmI := Finset.mem_Icc.mp (hJI hmJ)
          have hj : 1 ≤ j := by
            by_contra! hh
            have : j = 0 := by omega
            simp [this] at hmI
          have hjN : j ≤ N := by
            calc
              j = 1 * j := by simp
              _ ≤ k * j := Nat.mul_le_mul_right _ (by omega)
              _ ≤ N := hmI.2
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj, hjN⟩,
            by simpa [Nat.mul_comm] using hmJ⟩, Nat.mul_comm _ _⟩
        · intros
          rfl
      rw [Finset.sum_congr rfl hchange, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m hm
      rw [← Finset.sum_filter]
      have hdiv : I.filter (fun k => k ∣ m) = m.divisors := by
        have hmi := Finset.mem_Icc.mp (hJI hm)
        have hmp : 0 < m := by omega
        ext k
        simp only [Finset.mem_filter, Nat.mem_divisors, I, Finset.mem_Icc]
        exact ⟨fun h => ⟨h.2, by omega⟩, fun h =>
          ⟨⟨Nat.pos_of_dvd_of_pos h.1 hmp, (Nat.le_of_dvd hmp h.1).trans hmi.2⟩, h.1⟩⟩
      rw [hdiv, ← Finset.sum_mul, sum_Λ_divisors]
    have hTupper : (∑ q ∈ I, T q) ≤ l * ∑ m ∈ J, B m := by
      rw [hTsum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro m hm
      have hmI := Finset.mem_Icc.mp (hJI hm)
      have hmx : (m : ℝ) ≤ x := by
        have hn : (N : ℝ) ≤ x := by nlinarith
        exact (by exact_mod_cast hmI.2 : (m : ℝ) ≤ N).trans hn
      exact mul_le_mul_of_nonneg_right (Real.log_le_log
        (by exact_mod_cast (show 0 < m by omega)) hmx) (hBn _ hm)
    have hBsum : (∑ q ∈ I, if q ∈ J then B q else 0) = ∑ q ∈ J, B q := by
      rw [← Finset.sum_filter]
      congr 1
      ext q
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hq => ⟨hJI hq, hq⟩⟩
    have hpows : l ^ (A + 2) = l ^ A * l ^ 2 := by
      rw [Real.rpow_add hlp]
      norm_num
    have hy : 0 < l ^ A := Real.rpow_pos_of_pos hlp _
    have hls : 0 < l ^ 2 := by positivity
    have hsum₁ : ∑ m ∈ J, B m ≤ x / l ^ A := by
      apply hsum.trans
      rw [hpows]
      exact div_le_div_of_nonneg_left (by positivity) hy (by nlinarith)
    have hsum₂ : l * (∑ m ∈ J, B m) ≤ x / l ^ A := by
      calc
        _ ≤ l * (x / l ^ (A + 2)) := mul_le_mul_of_nonneg_left hsum hlp.le
        _ ≤ _ := by
          rw [hpows]
          apply (le_div_iff₀ hy).mpr
          have hh : l * (x / (l ^ A * l ^ 2)) * (l ^ A) = x / l := by
            field_simp
          rw [hh]
          exact div_le_self (by positivity) hl
    have hDsum : (N : ℝ) * D ≤ (Real.log 2)⁻¹ * (x / l ^ A) := by
      have hs : l ^ A * l ^ 2 ≤ R := by rwa [← hpows]
      have hh : R * l ^ 2 ≤ x / l ^ A := by
        apply (le_div_iff₀ hy).mpr
        calc
          _ = R * (l ^ A * l ^ 2) := by ring
          _ ≤ x := by rw [← hR2, pow_two]; gcongr
      calc
        _ ≤ R * D := mul_le_mul_of_nonneg_right hN (by positivity)
        _ = (Real.log 2)⁻¹ * (R * l ^ 2) := by dsimp [D]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
    simp only [W, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, I, Nat.card_Icc]
    simp only [Nat.add_sub_cancel]
    change (∑ q ∈ I, if q ∈ J then B q else 0) + c⁻¹ * (∑ q ∈ I, T q) +
      (N : ℝ) * D ≤ (1 + c⁻¹ + (Real.log 2)⁻¹) * x / l ^ A
    rw [hBsum]
    have hTfinal := mul_le_mul_of_nonneg_left (hTupper.trans hsum₂)
      (inv_nonneg.mpr hc.le)
    calc
      _ ≤ x / l ^ A + c⁻¹ * (x / l ^ A) + (Real.log 2)⁻¹ * (x / l ^ A) :=
        add_le_add (add_le_add hsum₁ hTfinal) hDsum
      _ = _ := by ring

end Conjectures.Goldbach

theorem Conjectures.Goldbach.BvEndpointSplit :
    let E := fun (X q a : ℕ) => |∑ n ∈ (Finset.Icc 1 X).filter (fun n => Nat.mod n q = Nat.mod a q), (ArithmeticFunction.vonMangoldt : ℕ → ℝ) n - (X : ℝ) / (q.totient : ℝ)|
(∀ A : ℝ, 0 < A → ∀ b : ℝ, 0 < b → ∃ B : ℕ → ℝ, ∃ X0 : ℕ, ∀ X ≥ X0,
  (∀ q ∈ Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (-b)⌋₊ + 1) ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊, ∀ a, Nat.Coprime a q → E X q a ≤ B q) ∧
  ∑ q ∈ Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (-b)⌋₊ + 1) ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊, B q ≤ (X : ℝ) / Real.log (X : ℝ) ^ A) →
∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, ∀ X : ℕ, (X : ℝ) ≥ X0 →
  ∃ B : ℕ → ℝ, (∀ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊, ∀ a, Nat.Coprime a q → E X q a ≤ B q) ∧
  ∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊, B q ≤ C * (X : ℝ) / Real.log (X : ℝ) ^ A := by
  exact Conjectures.Goldbach.BvEndpointSplit_aux
