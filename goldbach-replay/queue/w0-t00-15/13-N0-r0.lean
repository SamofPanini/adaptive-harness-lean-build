import Mathlib
import ResearchSupport.Defs

namespace Conjectures.Goldbach

private def slSet (z : ℕ) : Finset ℕ :=
  (Finset.range z).filter
    (fun n => n % 2 = 1 ∧ ∏ p ∈ n.primeFactors, p = n)

private def slInner (z d : ℕ) : Finset ℕ :=
  (Finset.range z).filter
    (fun m => m % 2 = 1 ∧ ∏ p ∈ m.primeFactors, p = m ∧
      Nat.Coprime m d ∧ d * m < z)

private def slPairs (z : ℕ) : Finset (ℕ × ℕ) :=
  ((slSet z).product (slSet z)).filter
    (fun x => Nat.Coprime x.2 x.1 ∧ x.1 * x.2 < z)

private def slF (p : ℕ) : ℝ :=
  ((p : ℝ) - 1) / ((p : ℝ) - 2)

private def slG (p : ℕ) : ℝ :=
  1 / ((p : ℝ) - 2)

private def slD (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, slF p

private def slM (m : ℕ) : ℝ :=
  1 / ∏ p ∈ m.primeFactors, ((p : ℝ) - 2)

private theorem sl_mem_set {z n : ℕ} :
    n ∈ slSet z ↔
      n < z ∧ n % 2 = 1 ∧ ∏ p ∈ n.primeFactors, p = n := by
  simp only [slSet, Finset.mem_filter, Finset.mem_range]

private theorem sl_mem_pairs {z : ℕ} {x : ℕ × ℕ} :
    x ∈ slPairs z ↔
      (x.1 ∈ slSet z ∧ x.2 ∈ slSet z) ∧
        (Nat.Coprime x.2 x.1 ∧ x.1 * x.2 < z) := by
  simp only [slPairs, Finset.mem_filter, Finset.mem_product]

private theorem sl_inner_eq (z d : ℕ) :
    slInner z d = (slSet z).filter (fun m => Nat.Coprime m d ∧ d * m < z) := by
  ext m
  simp only [slInner, Finset.mem_filter, Finset.mem_range, sl_mem_set]
  tauto

private theorem sl_ne_zero {n : ℕ} (h : n % 2 = 1) : n ≠ 0 := by
  rintro rfl
  simp at h

private theorem sl_mem_pf {p n : ℕ} (hn : n ≠ 0) :
    p ∈ n.primeFactors ↔ p.Prime ∧ p ∣ n := by
  first
  | solve | simp [Nat.mem_primeFactors, hn]
  | exact?

private theorem sl_pf_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  rw [Finset.mem_union, sl_mem_pf (mul_ne_zero ha hb), sl_mem_pf ha, sl_mem_pf hb]
  constructor
  · rintro ⟨hp, hab⟩
    have h : p ∣ a ∨ p ∣ b := by
      first
      | exact hp.dvd_mul.mp hab
      | exact (hp.dvd_mul a b).mp hab
      | exact?
    rcases h with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
    · exact ⟨hp, dvd_mul_of_dvd_left h b⟩
    · exact ⟨hp, dvd_mul_of_dvd_right h a⟩

private theorem sl_pf_prime {p : ℕ} (hp : p.Prime) :
    p.primeFactors = {p} := by
  ext q
  rw [sl_mem_pf hp.ne_zero, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hqp⟩
    have h : q = 1 ∨ q = p := by
      first
      | exact (Nat.dvd_prime hp).mp hqp
      | exact?
    exact h.resolve_left hq.ne_one
  · rintro rfl
    exact ⟨hp, dvd_rfl⟩

private theorem sl_pf_prod (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (∏ p ∈ s, p) ≠ 0 ∧ (∏ p ∈ s, p).primeFactors = s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hprime : p.Prime := hs p (Finset.mem_insert_self p s)
    obtain ⟨hn, he⟩ := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
    rw [Finset.prod_insert hp]
    refine ⟨mul_ne_zero hprime.ne_zero hn, ?_⟩
    rw [sl_pf_mul hprime.ne_zero hn, sl_pf_prime hprime, he]
    ext q
    simp

private theorem sl_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Nat.Coprime a b ↔ Disjoint a.primeFactors b.primeFactors := by
  rw [Finset.disjoint_left]
  constructor
  · intro hc p hpa hpb
    change a.gcd b = 1 at hc
    obtain ⟨hp, hda⟩ := (sl_mem_pf ha).mp hpa
    have hdb := ((sl_mem_pf hb).mp hpb).2
    have hg : p ∣ a.gcd b := Nat.dvd_gcd hda hdb
    rw [hc] at hg
    exact hp.ne_one (by simpa using hg)
  · intro hd
    change a.gcd b = 1
    by_contra h
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd h
    exact hd
      ((sl_mem_pf ha).mpr ⟨hp, dvd_trans hpg (Nat.gcd_dvd_left a b)⟩)
      ((sl_mem_pf hb).mpr ⟨hp, dvd_trans hpg (Nat.gcd_dvd_right a b)⟩)

private theorem sl_maps {z : ℕ} {x : ℕ × ℕ} (hx : x ∈ slPairs z) :
    x.1 * x.2 ∈ slSet z := by
  obtain ⟨⟨hd, hm⟩, hc, hlt⟩ := sl_mem_pairs.mp hx
  have hd' := sl_mem_set.mp hd
  have hm' := sl_mem_set.mp hm
  have hd₀ := sl_ne_zero hd'.2.1
  have hm₀ := sl_ne_zero hm'.2.1
  have hdis := (sl_coprime hd₀ hm₀).mp hc.symm
  apply sl_mem_set.mpr
  refine ⟨hlt, ?_, ?_⟩
  · simp [Nat.mul_mod, hd'.2.1, hm'.2.1]
  · rw [sl_pf_mul hd₀ hm₀, Finset.prod_union hdis, hd'.2.2, hm'.2.2]

private theorem sl_split {z k : ℕ} {x : ℕ × ℕ} (hx : x ∈ slPairs z)
    (hk : x.1 * x.2 = k) :
    x.1.primeFactors ⊆ k.primeFactors ∧
      k.primeFactors \ x.1.primeFactors = x.2.primeFactors := by
  obtain ⟨⟨hd, hm⟩, hc, _⟩ := sl_mem_pairs.mp hx
  have hd₀ := sl_ne_zero (sl_mem_set.mp hd).2.1
  have hm₀ := sl_ne_zero (sl_mem_set.mp hm).2.1
  have hdis := Finset.disjoint_left.mp ((sl_coprime hd₀ hm₀).mp hc.symm)
  have hu : k.primeFactors = x.1.primeFactors ∪ x.2.primeFactors := by
    rw [← hk, sl_pf_mul hd₀ hm₀]
  refine ⟨?_, ?_⟩
  · intro p hp
    rw [hu, Finset.mem_union]
    exact Or.inl hp
  · ext p
    simp only [Finset.mem_sdiff, hu, Finset.mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,
      fun hm' => ⟨Or.inr hm', fun hd' => hdis hd' hm'⟩⟩

private theorem sl_mod_factors {d m : ℕ} (h : d * m % 2 = 1) :
    d % 2 = 1 ∧ m % 2 = 1 := by
  rw [Nat.mul_mod] at h
  constructor
  · by_contra hd
    have hd₀ : d % 2 = 0 := by omega
    simp [hd₀] at h
  · by_contra hm
    have hm₀ : m % 2 = 0 := by omega
    simp [hm₀] at h

private theorem sl_fiber (z k : ℕ) (hk : k ∈ slSet z) :
    ∑ x ∈ (slPairs z).filter (fun x => x.1 * x.2 = k), slD x.1 * slM x.2 =
      ∑ t ∈ k.primeFactors.powerset,
        (∏ p ∈ t, slF p) * ∏ p ∈ k.primeFactors \ t, slG p := by
  classical
  refine Finset.sum_bij (fun x _ => x.1.primeFactors) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx', hprod⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_powerset.mpr (sl_split hx' hprod).1
  · intro x y hx hy hxy
    obtain ⟨hx', hxprod⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy', hyprod⟩ := Finset.mem_filter.mp hy
    have hxset := (sl_mem_pairs.mp hx').1
    have hyset := (sl_mem_pairs.mp hy').1
    have hxy' : x.1.primeFactors = y.1.primeFactors := hxy
    have hm : x.2.primeFactors = y.2.primeFactors := by
      calc
        x.2.primeFactors = k.primeFactors \ x.1.primeFactors :=
          (sl_split hx' hxprod).2.symm
        _ = k.primeFactors \ y.1.primeFactors := by rw [hxy']
        _ = y.2.primeFactors := (sl_split hy' hyprod).2
    have hdX := (sl_mem_set.mp hxset.1).2.2
    have hdY := (sl_mem_set.mp hyset.1).2.2
    have hmX := (sl_mem_set.mp hxset.2).2.2
    have hmY := (sl_mem_set.mp hyset.2).2.2
    apply Prod.ext
    · exact hdX.symm.trans ((congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) hxy').trans hdY)
    · exact hmX.symm.trans ((congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) hm).trans hmY)
  · intro t ht
    have hsub := Finset.mem_powerset.mp ht
    let u := k.primeFactors \ t
    let d : ℕ := ∏ p ∈ t, p
    let m : ℕ := ∏ p ∈ u, p
    obtain ⟨hklt, hkodd, hkprod⟩ := sl_mem_set.mp hk
    have hk₀ := sl_ne_zero hkodd
    have hprime : ∀ p ∈ k.primeFactors, Nat.Prime p :=
      fun _ hp => ((sl_mem_pf hk₀).mp hp).1
    have hd : d ≠ 0 ∧ d.primeFactors = t :=
      sl_pf_prod t (fun p hp => hprime p (hsub hp))
    have hm : m ≠ 0 ∧ m.primeFactors = u :=
      sl_pf_prod u (fun p hp => hprime p (Finset.mem_sdiff.mp hp).1)
    have hdis : Disjoint t u := by
      rw [Finset.disjoint_left]
      intro p hp hpu
      exact (Finset.mem_sdiff.mp hpu).2 hp
    have hu : t ∪ u = k.primeFactors := by
      ext p
      simp only [u, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (hp | hp)
        · exact hsub hp
        · exact hp.1
      · intro hp
        by_cases hpt : p ∈ t
        · exact Or.inl hpt
        · exact Or.inr ⟨hp, hpt⟩
    have hdm : d * m = k := by
      calc
        d * m = ∏ p ∈ t ∪ u, p := (Finset.prod_union hdis).symm
        _ = k := by rw [hu, hkprod]
    have hc : Nat.Coprime m d := by
      apply (sl_coprime hm.1 hd.1).mpr
      rw [hm.2, hd.2]
      exact hdis.symm
    have hodd : d % 2 = 1 ∧ m % 2 = 1 :=
      sl_mod_factors (show d * m % 2 = 1 by rw [hdm, hkodd])
    have hdlt : d < z := by
      have hle : d ≤ d * m := by
        simpa using Nat.mul_le_mul_left d (Nat.pos_of_ne_zero hm.1)
      exact lt_of_le_of_lt hle (hdm ▸ hklt |> fun _ => by simpa only [hdm] using hklt)
    have hmlt : m < z := by
      have hle : m ≤ d * m := by
        simpa using Nat.mul_le_mul_right m (Nat.pos_of_ne_zero hd.1)
      exact lt_of_le_of_lt hle (show d * m < z by rw [hdm]; exact hklt)
    have hds : d ∈ slSet z := sl_mem_set.mpr ⟨hdlt, hodd.1, by rw [hd.2]⟩
    have hms : m ∈ slSet z := sl_mem_set.mpr ⟨hmlt, hodd.2, by rw [hm.2]⟩
    have hx : (d, m) ∈ slPairs z :=
      sl_mem_pairs.mpr ⟨⟨hds, hms⟩, hc, by change d * m < z; rw [hdm]; exact hklt⟩
    exact ⟨(d, m), Finset.mem_filter.mpr ⟨hx, hdm⟩, hd.2⟩
  · intro x hx
    obtain ⟨hx', hprod⟩ := Finset.mem_filter.mp hx
    have he := (sl_split hx' hprod).2
    simp only [slD, slM, slG, he, one_div, Finset.prod_inv_distrib]

private theorem sl_regroup {α β : Type*} [DecidableEq β]
    (A : Finset α) (B : Finset β) (f : α → β) (w : α → ℝ)
    (hf : ∀ a ∈ A, f a ∈ B) :
    ∑ a ∈ A, w a = ∑ b ∈ B, ∑ a ∈ A.filter (fun a => f a = b), w a := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hne
    simp [Ne.symm hne]
  · intro hn
    exact (hn (hf a ha)).elim

private theorem sl_expand (k : ℕ) :
    ∑ t ∈ k.primeFactors.powerset,
        (∏ p ∈ t, slF p) * ∏ p ∈ k.primeFactors \ t, slG p =
      ∏ p ∈ k.primeFactors, (p : ℝ) / ((p : ℝ) - 2) := by
  classical
  calc
    _ = ∏ p ∈ k.primeFactors, (slF p + slG p) := by
      symm
      first
      | exact Finset.prod_add _ _ _
      | solve | rw [Finset.prod_add]
      | solve | simp only [Finset.prod_add, mul_comm, add_comm]
      | exact?
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p _
      simp only [slF, slG, ← add_div, sub_add_cancel]

theorem SelbergLambdaAbsSumIdentity :
    ∀ z : ℕ, ∑ d ∈ (Finset.range z).filter (fun d => d % 2 = 1 ∧ ∏ p ∈ d.primeFactors, p = d), (∏ p ∈ d.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) * ∑ m ∈ (Finset.range z).filter (fun m => m % 2 = 1 ∧ ∏ p ∈ m.primeFactors, p = m ∧ Nat.Coprime m d ∧ d * m < z), (1 : ℝ) / ∏ p ∈ m.primeFactors, ((p : ℝ) - 2) = ∑ k ∈ (Finset.range z).filter (fun d => d % 2 = 1 ∧ ∏ p ∈ d.primeFactors, p = d), ∏ p ∈ k.primeFactors, (p : ℝ) / ((p : ℝ) - 2) := by
  intro z
  classical
  change (∑ d ∈ slSet z, slD d * ∑ m ∈ slInner z d, slM m) =
    ∑ k ∈ slSet z, ∏ p ∈ k.primeFactors, (p : ℝ) / ((p : ℝ) - 2)
  calc
    _ = ∑ d ∈ slSet z,
        ∑ m ∈ (slSet z).filter (fun m => Nat.Coprime m d ∧ d * m < z),
          slD d * slM m := by
      apply Finset.sum_congr rfl
      intro d _
      rw [sl_inner_eq, Finset.mul_sum]
    _ = ∑ x ∈ slPairs z, slD x.1 * slM x.2 := by
      simp only [slPairs, Finset.sum_filter]
      first
      | solve | rw [Finset.sum_product]
      | solve | rw [Finset.sum_product']
      | symm; exact?
    _ = ∑ k ∈ slSet z,
        ∑ x ∈ (slPairs z).filter (fun x => x.1 * x.2 = k), slD x.1 * slM x.2 :=
      sl_regroup (slPairs z) (slSet z) (fun x => x.1 * x.2)
        (fun x => slD x.1 * slM x.2) (fun _ hx => sl_maps hx)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      exact (sl_fiber z k hk).trans (sl_expand k)

end Conjectures.Goldbach
