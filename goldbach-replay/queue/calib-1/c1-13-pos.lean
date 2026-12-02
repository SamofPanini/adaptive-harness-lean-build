import Mathlib

open Finset
namespace SelbergIdentity
private def good (n : ℕ) : Prop := n % 2 = 1 ∧ ∏ p ∈ n.primeFactors, p = n
private instance (n : ℕ) : Decidable (good n) := inferInstanceAs (Decidable (_ ∧ _))
private lemma sg {n : ℕ} (h : good n) : Squarefree n :=
  h.2 ▸ Nat.squarefree_prod_primeFactors n
private def den (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, ((p : ℝ) - 2)
private lemma mulgood {a b : ℕ} (ha : good a) (hb : good b) (hc : a.Coprime b) :
    good (a*b) := by
  refine ⟨?_, Nat.prod_primeFactors_of_squarefree (Nat.squarefree_mul_iff.mpr ⟨hc,sg ha,sg hb⟩)⟩
  rw [Nat.mul_mod, ha.1, hb.1]
private lemma splitgood {a b : ℕ} (h : good (a*b)) : good a ∧ good b ∧ a.Coprime b := by
  obtain ⟨hc,ha,hb⟩ := Nat.squarefree_mul_iff.mp (sg h)
  have hh := h.1
  rw [Nat.mul_mod] at hh
  have := Nat.mod_lt a (by decide : 0 < 2)
  have := Nat.mod_lt b (by decide : 0 < 2)
  have ha1 : a % 2 = 1 := by
    by_contra hx
    have h0 : a % 2 = 0 := by omega
    simp [h0] at hh
  have hb1 : b % 2 = 1 := by
    by_contra hx
    have h0 : b % 2 = 0 := by omega
    simp [h0] at hh
  exact ⟨⟨ha1,Nat.prod_primeFactors_of_squarefree ha⟩,⟨hb1,Nat.prod_primeFactors_of_squarefree hb⟩,hc⟩
private lemma weight {a b : ℕ} (h : good a) (hc : a.Coprime b) :
    (∏ p ∈ a.primeFactors, ((p : ℝ)-1)/((p : ℝ)-2)) * (1/den b) = (a.totient : ℝ)/den (a*b) := by
  have hn : 0 < a := by have := h.1; omega
  have ht := Nat.totient_mul_prod_primeFactors a
  rw [h.2, mul_comm a] at ht
  have ht' := Nat.eq_of_mul_eq_mul_right hn ht
  have hc' : Disjoint a.primeFactors b.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have h1 := hc.gcd_eq_one
    have hd := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq)
    rw [h1] at hd
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one hd
  have htR : (a.totient : ℝ) = ∏ p ∈ a.primeFactors, ((p:ℝ)-1) := by
    rw [ht']; push_cast
    exact Finset.prod_congr rfl fun p hp => Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le
  rw [htR, Finset.prod_div_distrib]
  unfold den
  rw [hc.primeFactors_mul, Finset.prod_union hc']
  ring

private lemma inner {z d : ℕ} (hd : good d) :
    (∑ m ∈ (range z).filter (fun m => good m ∧ m.Coprime d ∧ d*m < z),
      (∏ p ∈ d.primeFactors, ((p:ℝ)-1)/((p:ℝ)-2)) * (1 / den m)) =
    ∑ k ∈ ((range z).filter good).filter (fun k => d ∈ k.divisors), (d.totient : ℝ)/den k := by
  have hdpos : 0 < d := by have := hd.1; omega
  apply Finset.sum_bij (fun m _ => d*m)
  · intro m hm
    obtain ⟨_, hg, hc, hz⟩ := Finset.mem_filter.mp hm
    have hpos : 0 < m := by have := hg.1; omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hz, mulgood hd hg hc.symm⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right d m, Nat.mul_ne_zero hdpos.ne' hpos.ne'⟩⟩
  · intro m _ n _ he
    exact Nat.eq_of_mul_eq_mul_left hdpos he
  · intro k hk
    obtain ⟨hkg,hdv⟩ := mem_filter.mp hk
    obtain ⟨hkz,hg⟩ := mem_filter.mp hkg
    obtain ⟨m, rfl⟩ := (Nat.mem_divisors.mp hdv).1
    obtain ⟨_,hm,hc⟩ := splitgood hg
    have hlt := mem_range.mp hkz
    have hmle : m ≤ d*m := Nat.le_mul_of_pos_left m hdpos
    exact ⟨m,mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt hmle hlt), hm,hc.symm,hlt⟩,rfl⟩
  · intro m hm
    exact weight hd (mem_filter.mp hm).2.2.1.symm

private lemma allDiv {k z : ℕ} (hg : good k) (hk : k < z) :
    ((range z).filter good).filter (fun d => d ∈ k.divisors) = k.divisors := by
  ext d
  rw [mem_filter]
  refine ⟨And.right, fun hd => ⟨?_,hd⟩⟩
  obtain ⟨hm,hn⟩ := Nat.mem_divisors.mp hd
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hm
  obtain ⟨m,rfl⟩ := hm
  exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt hle hk),(splitgood hg).1⟩

private lemma finish (z : ℕ) :
    (∑ d ∈ (range z).filter good, (∏ p ∈ d.primeFactors, ((p:ℝ)-1)/((p:ℝ)-2)) *
      ∑ m ∈ (range z).filter (fun m => good m ∧ m.Coprime d ∧ d*m < z), (1 / den m)) =
    ∑ k ∈ (range z).filter good, ∏ p ∈ k.primeFactors, (p:ℝ)/((p:ℝ)-2) := by
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ d ∈ (range z).filter good, ∑ k ∈ ((range z).filter good).filter
        (fun k => d ∈ k.divisors), (d.totient:ℝ)/den k :=
      sum_congr rfl fun d hd => inner (mem_filter.mp hd).2
    _ = ∑ k ∈ (range z).filter good, ∑ d ∈ ((range z).filter good).filter
        (fun d => d ∈ k.divisors), (d.totient:ℝ)/den k := by
      generalize (range z).filter good = s
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      obtain ⟨hlt,hg⟩ := mem_filter.mp hk
      rw [allDiv hg (mem_range.mp hlt), ← Finset.sum_div, Finset.prod_div_distrib]
      congr 1
      rw [← Nat.cast_sum, Nat.sum_totient, ← Nat.cast_prod, hg.2]
end SelbergIdentity

theorem Conjectures.Goldbach.SelbergLambdaAbsSumIdentity :
    ∀ z : ℕ, ∑ d ∈ (Finset.range z).filter (fun d => d % 2 = 1 ∧ ∏ p ∈ d.primeFactors, p = d), (∏ p ∈ d.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) * ∑ m ∈ (Finset.range z).filter (fun m => m % 2 = 1 ∧ ∏ p ∈ m.primeFactors, p = m ∧ Nat.Coprime m d ∧ d * m < z), (1 : ℝ) / ∏ p ∈ m.primeFactors, ((p : ℝ) - 2) = ∑ k ∈ (Finset.range z).filter (fun d => d % 2 = 1 ∧ ∏ p ∈ d.primeFactors, p = d), ∏ p ∈ k.primeFactors, (p : ℝ) / ((p : ℝ) - 2) := by
  intro z
  calc
    _ = _ := ?_
    _ = _ := SelbergIdentity.finish z
    _ = _ := ?_
  · apply Finset.sum_congr
    · ext d; simp only [Finset.mem_filter, SelbergIdentity.good]
    · intro d _
      congr 1
      apply Finset.sum_congr
      · ext m; simp only [Finset.mem_filter, SelbergIdentity.good, and_assoc]
      · intro _ _; rfl
  · apply Finset.sum_congr
    · ext d; simp only [Finset.mem_filter, SelbergIdentity.good]
    · intro _ _; rfl
