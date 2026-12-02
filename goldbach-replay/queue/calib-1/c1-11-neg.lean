import Conjectures.Goldbach.FinitePostBoundaryThrough524288

/-!
Finite interval F03 in the fourth Goldbach task proposal. The 68 anchors and
the generic bit lemmas are reused from the verified module
Conjectures.Goldbach.FinitePostBoundaryThrough524288 (Anders Hafreager chain,
Apache License 2.0). The four repair offsets 39221, 14649, 8759 and 651 are
certified here with fresh Lucas witnesses, whose full p-1 factorisations and
primitive roots were computed with SymPy. The small-factor sieve runs through
1015 over a window of width 1032204, so every survivor below the bound is
prime, and the half-open target interval covers every even n strictly below
4*10^18 + 786434.
-/
namespace PostBoundary786432.Anchors

private theorem cert2719 : Nat.Prime 2719 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 151] }])

private theorem cert6359 : Nat.Prime 6359 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 11, 17] }])

private theorem cert7621 : Nat.Prime 7621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 127] }])

private theorem cert13099 : Nat.Prime 13099 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 37, 59] }])

private theorem cert14561 : Nat.Prime 14561 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 13] }])

private theorem cert136711 : Nat.Prime 136711 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 7, 31] }])

private theorem cert174017 : Nat.Prime 174017 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2719] }]) [cert2719]

private theorem cert206821 : Nat.Prime 206821 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 383] }])

private theorem cert293081 : Nat.Prime 293081 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17, 431] }])

private theorem cert5220511 : Nat.Prime 5220511 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 174017] }]) [cert174017]

private theorem cert5928911 : Nat.Prime 5928911 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 13, 59, 773] }])

private theorem cert6278295493 : Nat.Prime 6278295493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 29, 59, 14561] }]) [cert14561]

private theorem cert9090909090909071 : Nat.Prime 9090909090909071 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 5, 19, 7621, 6278295493] }]) [cert7621, cert6278295493]

private theorem cert26666666666666569 : Nat.Prime 26666666666666569 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 13099, 136711, 206821] }]) [cert13099, cert136711, cert206821]

private theorem cert3999999999999960779 : Nat.Prime 3999999999999960779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 181, 6359, 293081, 5928911] }]) [cert6359, cert293081, cert5928911]

private theorem cert3999999999999985351 : Nat.Prime 3999999999999985351 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 26666666666666569] }]) [cert26666666666666569]

private theorem cert3999999999999991241 : Nat.Prime 3999999999999991241 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 9090909090909071] }]) [cert9090909090909071]

private theorem cert3999999999999999349 : Nat.Prime 3999999999999999349 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 31, 61, 283, 491, 5220511] }]) [cert5220511]

def newOffsets : List ℕ := [39221, 14649, 8759, 651]

def offsets : List ℕ := PostBoundary524288.Anchors.offsets ++ newOffsets

private def certifiedNewOffsets : List {s : ℕ // (4000000000000000000 - s).Prime} :=
  [⟨39221, cert3999999999999960779⟩,
   ⟨14649, cert3999999999999985351⟩,
   ⟨8759, cert3999999999999991241⟩,
   ⟨651, cert3999999999999999349⟩]

/-- Lucas certificates establish primality of every large summand. -/
theorem anchors_prime (a : ℕ) (ha : a ∈ offsets) : Nat.Prime (4000000000000000000 - a) := by
  rcases List.mem_append.mp ha with h | h
  · exact PostBoundary524288.Anchors.anchors_prime a h
  · have hm : a ∈ certifiedNewOffsets.map Subtype.val := h
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hm
    exact s.property

end PostBoundary786432.Anchors

/-! An exact finite Goldbach cover using a checked sieve of bit positions.
The generic mask lemmas are imported from the 524288 module. The kernel
verifies the new multiples pattern through 1015 and the translation closure
of the target bitmap, which suffice for the primality proof. -/

namespace PostBoundary786432.Cover

open PostBoundary524288.Cover

def divisors : List ℕ := (List.range 1014).map (· + 2)
def width : ℕ := 1032204

def survivors : ℕ := lowMask width ^^^ unionBy (period width) divisors

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem periods_checked : divisors.all (fun d => advances width d (period width d)) = true := by
  decide +kernel

theorem survivors_prime {q : ℕ} (hq : 2 ≤ q) (hlt : q < width)
    (hb : survivors.testBit q = true) : Nat.Prime q := by
  by_contra hcomp
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < q) hcomp
  have hlo := (Nat.minFac_prime (by omega : q ≠ 1)).two_le
  have hupper : q.minFac < 1016 := by
    by_contra! hlarge
    have hone := Nat.mul_le_mul hlarge hlarge
    rw [pow_two] at hsq
    change q < 1032204 at hlt
    omega
  have hd : q.minFac ∈ divisors := by
    apply List.mem_map.mpr
    exact ⟨q.minFac - 2, List.mem_range.mpr (by omega), by omega⟩
  have hcheck := (List.all_eq_true.mp periods_checked) q.minFac hd
  obtain ⟨k, hdiv⟩ := Nat.minFac_dvd q
  have hp := multiples_in_mask hcheck k (by simpa only [← hdiv] using hlt)
  rw [← hdiv] at hp
  have hbad := (unionBy_bit (period width) divisors q).2 ⟨q.minFac, hd, hp⟩
  simp [survivors, Nat.testBit_xor, lowMask_bit, hlt, hbad] at hb

end PostBoundary786432.Cover

namespace PostBoundary786432.Cover

open PostBoundary524288.Cover
open PostBoundary786432.Anchors (offsets)

/-- Bit `2*k` selects a certified complement of a large anchor for
the target `4*10^18 + 524290 + 2*k`. -/
def targetBits : ℕ := unionBy (fun a => survivors >>> (a + 524290)) offsets

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem targets_checked : advances 262144 2 targetBits = true := by
  decide +kernel

theorem offset_bound {a : ℕ} (h : a ∈ offsets) : a ≤ 245771 := by
  have checked : offsets.all (fun v => decide (v ≤ 245771)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked a h)

end PostBoundary786432.Cover

open PostBoundary786432.Anchors (offsets)
open PostBoundary786432.Cover in
theorem Conjectures.Goldbach.FinitePostBoundaryThrough786432 :
    ∀ n : ℕ, 4 * 10^18 + 524290 ≤ n → n < 4 * 10^18 + 786434 → 2 ∣ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  intro n hlo hhi he
  obtain ⟨half, hhalf⟩ := he
  let k := half - 2000000000000262145
  have heq : n = 4000000000000000000 + 524290 + 2*k := by dsimp [k]; omega
  have hpos : 2*k < 262144 := by omega
  have hbit := PostBoundary524288.Cover.multiples_in_mask targets_checked k hpos
  obtain ⟨a, ha, hsmall⟩ := (PostBoundary524288.Cover.unionBy_bit _ offsets (2*k)).1 hbit
  rw [Nat.testBit_shiftRight] at hsmall
  have bound := offset_bound ha
  have hp := PostBoundary786432.Anchors.anchors_prime a ha
  have hq := survivors_prime (q := a + 524290 + 2*k) (by omega)
    (by change _ < 1032204; omega) hsmall
  exact ⟨4000000000000000000 - a, a + 524290 + 2*k, hp, hq, by omega⟩
