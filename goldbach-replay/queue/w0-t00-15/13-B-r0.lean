import Mathlib
import ResearchSupport.Defs

open scoped BigOperators

noncomputable section

namespace SelbergLambdaAbsSumIdentityProof

private abbrev Good (n : ℕ) : Prop :=
  n % 2 = 1 ∧ (∏ p ∈ n.primeFactors, p) = n

private def outer (z : ℕ) : Finset ℕ :=
  (Finset.range z).filter
    (fun n => n % 2 = 1 ∧ (∏ p ∈ n.primeFactors, p) = n)

private def inner (z d : ℕ) : Finset ℕ :=
  (Finset.range z).filter
    (fun m => m % 2 = 1 ∧ (∏ p ∈ m.primeFactors, p) = m ∧
      Nat.Coprime m d ∧ d * m < z)

private theorem mem_outer {z n : ℕ} :
    n ∈ outer z ↔ n < z ∧ Good n := by
  simp [outer, Good]

private theorem mem_inner {z d m : ℕ} :
    m ∈ inner z d ↔ m < z ∧ Good m ∧ Nat.Coprime m d ∧ d * m < z := by
  simp only [inner, Good, Finset.mem_filter, Finset.mem_range, and_assoc]

private theorem good_ne_zero {n : ℕ} (hn : Good n) : n ≠ 0 := by
  intro h
  have hodd := hn.1
  simp [h] at hodd

private theorem odd_prime_of_mem {n p : ℕ} (hn : Good n)
    (hp : p ∈ n.primeFactors) : p.Prime ∧ p % 2 = 1 := by
  obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
  refine ⟨hprime, ?_⟩
  have hodd := hn.1
  by_contra h
  have hzero : p % 2 = 0 := by omega
  have htwo : 2 ∣ p := Nat.dvd_of_mod_eq_zero hzero
  have hnzero : n % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans htwo hdiv)
  omega

private theorem factors_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_union]
  constructor
  · rintro ⟨hp, hab, _⟩
    have hdiv : p ∣ a ∨ p ∣ b := by
      first
      | exact hp.dvd_mul.mp hab
      | exact?
    rcases hdiv with h | h
    · exact Or.inl ⟨hp, h, ha⟩
    · exact Or.inr ⟨hp, h, hb⟩
  · rintro (⟨hp, h, _⟩ | ⟨hp, h, _⟩)
    · exact ⟨hp, dvd_trans h (show a ∣ a * b from ⟨b, rfl⟩), mul_ne_zero ha hb⟩
    · exact ⟨hp, dvd_trans h (show b ∣ a * b from ⟨a, Nat.mul_comm a b⟩),
        mul_ne_zero ha hb⟩

private theorem factors_prime {p : ℕ} (hp : p.Prime) :
    p.primeFactors = {p} := by
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hd, _⟩
    have h : q = 1 ∨ q = p := by
      first
      | exact (Nat.dvd_prime hp).mp hd
      | exact?
    exact h.resolve_left hq.ne_one
  · rintro rfl
    exact ⟨hp, dvd_rfl, hp.ne_zero⟩

private theorem coprime_iff_disjoint {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Nat.Coprime b a ↔ Disjoint a.primeFactors b.primeFactors := by
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro p hpa hpb
    obtain ⟨hp, hda, _⟩ := Nat.mem_primeFactors.mp hpa
    obtain ⟨_, hdb, _⟩ := Nat.mem_primeFactors.mp hpb
    change Nat.gcd b a = 1 at h
    have hd : p ∣ Nat.gcd b a := Nat.dvd_gcd hdb hda
    have hOne : p ∣ 1 := by simpa only [h] using hd
    exact hp.ne_one (by simpa using hOne)
  · intro h
    change Nat.gcd b a = 1
    by_contra hg
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hg
    exact (Finset.disjoint_left.mp h)
      (Nat.mem_primeFactors.mpr
        ⟨hp, dvd_trans hd (Nat.gcd_dvd_right b a), ha⟩)
      (Nat.mem_primeFactors.mpr
        ⟨hp, dvd_trans hd (Nat.gcd_dvd_left b a), hb⟩)

private theorem reconstruct (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p % 2 = 1) :
    Good (∏ p ∈ s, p) ∧ (∏ p ∈ s, p).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp [Good]
  | @insert p s hps ih =>
    obtain ⟨hp, hodd⟩ := hs p (Finset.mem_insert_self p s)
    obtain ⟨hsGood, hsFactors⟩ :=
      ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
    rw [Finset.prod_insert hps]
    have hFactors : (p * ∏ q ∈ s, q).primeFactors = insert p s := by
      rw [factors_mul hp.ne_zero (good_ne_zero hsGood), factors_prime hp, hsFactors]
      ext q
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    refine ⟨⟨?_, ?_⟩, hFactors⟩
    · rw [Nat.mul_mod, hodd, hsGood.1]
    · rw [hFactors, Finset.prod_insert hps]

private theorem join_good {a b : ℕ} (ha : Good a) (hb : Good b)
    (hc : Nat.Coprime b a) :
    Good (a * b) ∧ (a * b).primeFactors = a.primeFactors ∪ b.primeFactors ∧
      Disjoint a.primeFactors b.primeFactors := by
  have hu := factors_mul (good_ne_zero ha) (good_ne_zero hb)
  have hd := (coprime_iff_disjoint (good_ne_zero ha) (good_ne_zero hb)).mp hc
  refine ⟨⟨?_, ?_⟩, hu, hd⟩
  · rw [Nat.mul_mod, ha.1, hb.1]
  · rw [hu, Finset.prod_union hd, ha.2, hb.2]

private theorem union_sdiff_of_subset {s t : Finset ℕ} (ht : t ⊆ s) :
    t ∪ (s \ t) = s := by
  ext p
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (hp | ⟨hp, _⟩)
    · exact ht hp
    · exact hp
  · intro hp
    by_cases h : p ∈ t
    · exact Or.inl h
    · exact Or.inr ⟨hp, h⟩

private theorem sdiff_union_left {s t : Finset ℕ} (h : Disjoint s t) :
    (s ∪ t) \ s = t := by
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · intro hp
    exact hp.1.resolve_left hp.2
  · intro hp
    exact ⟨Or.inr hp, fun hs => Finset.disjoint_left.mp h hs hp⟩

private def aWeight (p : ℕ) : ℝ := ((p : ℝ) - 1) / ((p : ℝ) - 2)

private def bWeight (p : ℕ) : ℝ := 1 / ((p : ℝ) - 2)

private theorem reciprocal_product (s : Finset ℕ) :
    (1 : ℝ) / (∏ p ∈ s, ((p : ℝ) - 2)) = ∏ p ∈ s, bWeight p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, ← ih]
    unfold bWeight
    rw [div_mul_div_comm, one_mul]

private abbrev FactorPair := Sigma (fun _ : ℕ => ℕ)
private abbrev PrimeSubset := Sigma (fun _ : ℕ => Finset ℕ)

private theorem sigma_sum {α β : Type*} (s : Finset α) (t : α → Finset β)
    (f : (Sigma fun _ : α => β) → ℝ) :
    (∑ x ∈ s.sigma t, f x) = ∑ i ∈ s, ∑ j ∈ t i, f ⟨i, j⟩ := by
  first
  | solve
    | apply Finset.sum_sigma'
    | apply Finset.sum_sigma
  | exact?

private theorem reindex (z : ℕ) :
    (∑ x ∈ (outer z).sigma (inner z),
      (∏ p ∈ x.1.primeFactors, aWeight p) * ∏ p ∈ x.2.primeFactors, bWeight p) =
    ∑ y ∈ (outer z).sigma (fun k => k.primeFactors.powerset),
      (∏ p ∈ y.2, aWeight p) * ∏ p ∈ y.1.primeFactors \ y.2, bWeight p := by
  classical
  have source {x : FactorPair} (hx : x ∈ (outer z).sigma (inner z)) :
      Good x.1 ∧ Good x.2 ∧ Nat.Coprime x.2 x.1 ∧ x.1 * x.2 < z := by
    obtain ⟨hd, hm⟩ := Finset.mem_sigma.mp hx
    obtain ⟨_, hmGood, hc, hz⟩ := mem_inner.mp hm
    exact ⟨(mem_outer.mp hd).2, hmGood, hc, hz⟩
  refine Finset.sum_bij
    (fun x _ => (⟨x.1 * x.2, x.1.primeFactors⟩ : PrimeSubset)) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hd, hm, hc, hz⟩ := source hx
    obtain ⟨hk, hu, _⟩ := join_good hd hm hc
    refine Finset.mem_sigma.mpr ⟨mem_outer.mpr ⟨hz, hk⟩, Finset.mem_powerset.mpr ?_⟩
    intro p hp
    rw [hu]
    exact Finset.mem_union.mpr (Or.inl hp)
  · intro x hx y hy he
    obtain ⟨hxd, _, _, _⟩ := source hx
    obtain ⟨hyd, _, _, _⟩ := source hy
    have hmul : x.1 * x.2 = y.1 * y.2 :=
      congrArg (fun v : PrimeSubset => v.1) he
    have hset : x.1.primeFactors = y.1.primeFactors :=
      congrArg (fun v : PrimeSubset => v.2) he
    have hd : x.1 = y.1 := hxd.2.symm.trans (by rw [hset, hyd.2])
    have hcancel : x.1 * x.2 = x.1 * y.2 := by
      simpa only [hd] using hmul
    have hpos : 0 < x.1 := Nat.pos_of_ne_zero (good_ne_zero hxd)
    have hm : x.2 = y.2 := by
      first
      | exact Nat.eq_of_mul_eq_mul_left hpos hcancel
      | exact?
    exact Sigma.ext hd (heq_of_eq hm)
  · intro y hy
    obtain ⟨hky, hty⟩ := Finset.mem_sigma.mp hy
    obtain ⟨hkz, hkGood⟩ := mem_outer.mp hky
    have ht : y.2 ⊆ y.1.primeFactors := Finset.mem_powerset.mp hty
    let d : ℕ := ∏ p ∈ y.2, p
    let m : ℕ := ∏ p ∈ y.1.primeFactors \ y.2, p
    have hdData : Good d ∧ d.primeFactors = y.2 :=
      reconstruct y.2 (fun p hp => odd_prime_of_mem hkGood (ht hp))
    have hmData : Good m ∧ m.primeFactors = y.1.primeFactors \ y.2 :=
      reconstruct (y.1.primeFactors \ y.2)
        (fun p hp => odd_prime_of_mem hkGood (Finset.mem_sdiff.mp hp).1)
    have hdis : Disjoint y.2 (y.1.primeFactors \ y.2) := by
      apply Finset.disjoint_left.mpr
      intro p hp hp'
      exact (Finset.mem_sdiff.mp hp').2 hp
    have hc : Nat.Coprime m d := by
      apply (coprime_iff_disjoint (good_ne_zero hdData.1) (good_ne_zero hmData.1)).mpr
      rw [hdData.2, hmData.2]
      exact hdis
    have hmul : d * m = y.1 := by
      calc
        d * m = ∏ p ∈ y.2 ∪ (y.1.primeFactors \ y.2), p :=
          (Finset.prod_union hdis).symm
        _ = y.1 := by rw [union_sdiff_of_subset ht, hkGood.2]
    have hdz : d * m < z := hmul.symm ▸ hkz
    have hdPos : 1 ≤ d := by
      have := good_ne_zero hdData.1
      omega
    have hmPos : 1 ≤ m := by
      have := good_ne_zero hmData.1
      omega
    have hdLe : d ≤ d * m := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left d hmPos
    have hmLe : m ≤ d * m := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right m hdPos
    refine ⟨(⟨d, m⟩ : FactorPair), Finset.mem_sigma.mpr
      ⟨mem_outer.mpr ⟨lt_of_le_of_lt hdLe hdz, hdData.1⟩,
        mem_inner.mpr ⟨lt_of_le_of_lt hmLe hdz, hmData.1, hc, hdz⟩⟩, ?_⟩
    exact Sigma.ext hmul (heq_of_eq hdData.2)
  · intro x hx
    obtain ⟨hd, hm, hc, _⟩ := source hx
    obtain ⟨_, hu, hdis⟩ := join_good hd hm hc
    change
      (∏ p ∈ x.1.primeFactors, aWeight p) * (∏ p ∈ x.2.primeFactors, bWeight p) =
        (∏ p ∈ x.1.primeFactors, aWeight p) *
          (∏ p ∈ (x.1 * x.2).primeFactors \ x.1.primeFactors, bWeight p)
    rw [hu, sdiff_union_left hdis]

private theorem expand (s : Finset ℕ) :
    (∑ t ∈ s.powerset, (∏ p ∈ t, aWeight p) * ∏ p ∈ s \ t, bWeight p) =
      ∏ p ∈ s, (p : ℝ) / ((p : ℝ) - 2) := by
  calc
    _ = ∏ p ∈ s, (aWeight p + bWeight p) := by
      symm
      first
      | solve
        | apply Finset.prod_add
      | exact?
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p _
      unfold aWeight bWeight
      rw [← add_div, sub_add_cancel]

end SelbergLambdaAbsSumIdentityProof

open SelbergLambdaAbsSumIdentityProof in
theorem Conjectures.Goldbach.SelbergLambdaAbsSumIdentity :
    ∀ z : ℕ, ∑ d ∈ (Finset.range z).filter (fun d => d % 2 = 1 ∧ ∏ p ∈ d.primeFactors, p = d), (∏ p ∈ d.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) * ∑ m ∈ (Finset.range z).filter (fun m => m % 2 = 1 ∧ ∏ p ∈ m.primeFactors, p = m ∧ Nat.Coprime m d ∧ d * m < z), (1 : ℝ) / ∏ p ∈ m.primeFactors, ((p : ℝ) - 2) = ∑ k ∈ (Finset.range z).filter (fun d => d % 2 = 1 ∧ ∏ p ∈ d.primeFactors, p = d), ∏ p ∈ k.primeFactors, (p : ℝ) / ((p : ℝ) - 2) := by
  intro z
  change
    (∑ d ∈ outer z, (∏ p ∈ d.primeFactors, aWeight p) *
      ∑ m ∈ inner z d, (1 : ℝ) / (∏ p ∈ m.primeFactors, ((p : ℝ) - 2))) =
      ∑ k ∈ outer z, ∏ p ∈ k.primeFactors, (p : ℝ) / ((p : ℝ) - 2)
  calc
    _ = ∑ d ∈ outer z, ∑ m ∈ inner z d,
        (∏ p ∈ d.primeFactors, aWeight p) * ∏ p ∈ m.primeFactors, bWeight p := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [reciprocal_product]
    _ = ∑ k ∈ outer z, ∑ t ∈ k.primeFactors.powerset,
        (∏ p ∈ t, aWeight p) * ∏ p ∈ k.primeFactors \ t, bWeight p := by
      simpa only [sigma_sum] using reindex z
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      exact expand k.primeFactors
