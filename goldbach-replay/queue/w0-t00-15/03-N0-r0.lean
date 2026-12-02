import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Conjectures.Goldbach
namespace Seam316

private def modPower (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, e =>
    if e = 0 then 1 % m
    else
      let b := modPower m a k (e / 2)
      if e % 2 = 0 then (b * b) % m else (b * b * a) % m

private theorem castRem {r m : ℕ} (h : r ∣ m) (x : ℕ) :
    ((x % m : ℕ) : ZMod r) = (x : ZMod r) := by
  have hm : (m : ZMod r) = 0 := by
    obtain ⟨j, rfl⟩ := h
    simp
  have hh := congrArg (fun t : ℕ => (t : ZMod r)) (Nat.mod_add_div x m)
  simpa [Nat.cast_add, Nat.cast_mul, hm] using hh

private theorem castPower {r m : ℕ} (h : r ∣ m) (a : ℕ) :
    ∀ k e : ℕ, e < 2 ^ k →
      ((modPower m a k e : ℕ) : ZMod r) = (a : ZMod r) ^ e := by
  intro k
  induction k with
  | zero =>
    intro e he
    have hz : e = 0 := by
      simp only [pow_zero] at he
      omega
    subst e
    simp [modPower, castRem h]
  | succ k ih =>
    intro e he
    rw [modPower]
    split
    · rename_i hz
      simp [hz, castRem h]
    · have hh : e / 2 < 2 ^ k := by
        rw [pow_succ] at he
        omega
      split
      · rw [castRem h, Nat.cast_mul, ih _ hh, ← pow_add]
        congr 1 <;> omega
      · rw [castRem h, Nat.cast_mul, Nat.cast_mul, ih _ hh, ← pow_add, ← pow_succ]
        congr 1 <;> omega

private def euclid : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b
  | k + 1, a, b => if a = 0 then b else euclid k (b % a) a

private theorem dvdEuclid (k d a b : ℕ) (ha : d ∣ a) (hb : d ∣ b) :
    d ∣ euclid k a b := by
  induction k generalizing a b with
  | zero => exact hb
  | succ k ih =>
    rw [euclid]
    split
    · exact hb
    · have hh : b - a * (b / a) = b % a := by
        have := Nat.mod_add_div b a
        omega
      have hd : d ∣ b % a := by
        rw [← hh]
        exact Nat.dvd_sub hb (dvd_mul_of_dvd_left ha _)
      exact ih _ _ hd ha

private def cert (N c e a d : ℕ) : Bool :=
  let f := c ^ e
  let m := (N - 1) / f
  let u := m % f
  let s := m / f
  let D := u * u - 4 * s
  let E := m * c ^ (e - 1)
  let w := modPower N a 1100 E
  decide (2 ≤ N ∧ 2 ≤ f ∧ 0 < e ∧ N - 1 = f * m ∧ 2 * N < f ^ 3 ∧
    d * d < D ∧ D < (d + 1) * (d + 1) ∧ E < 2 ^ 1100 ∧ c < 2 ^ 1100 ∧
    modPower N w 1100 c = 1 ∧ euclid 2200 (w - 1) N = 1)

private theorem squareGap (a b : ℕ) :
    ∃ z : ℕ, (a + b) * (a + b) = 4 * (a * b) + z * z := by
  rcases le_total a b with h | h
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, b = a + t := ⟨b - a, by omega⟩
    exact ⟨t, by ring⟩
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, a = b + t := ⟨a - b, by omega⟩
    exact ⟨t, by ring⟩

private theorem primeOfCert {N c e a d : ℕ} (hc : c.Prime)
    (h : cert N c e a d = true) : N.Prime := by
  let f := c ^ e
  let m := (N - 1) / f
  let E := m * c ^ (e - 1)
  let w := modPower N a 1100 E
  let D := (m % f) * (m % f) - 4 * (m / f)
  have H : 2 ≤ N ∧ 2 ≤ f ∧ 0 < e ∧ N - 1 = f * m ∧ 2 * N < f ^ 3 ∧
      d * d < D ∧ D < (d + 1) * (d + 1) ∧ E < 2 ^ 1100 ∧ c < 2 ^ 1100 ∧
      modPower N w 1100 c = 1 ∧ euclid 2200 (w - 1) N = 1 := by
    simpa only [cert, decide_eq_true_eq] using h
  obtain ⟨hN, hf, he, hNm, hbound, hD₁, hD₂, hE, hcb, hpower, hg⟩ := H
  have hfpos : 0 < f := by omega
  have hrule : ∀ r : ℕ, r.Prime → r ∣ N → f ∣ r - 1 := by
    intro r hr hrN
    letI : Fact r.Prime := ⟨hr⟩
    let b : ZMod r := (a : ZMod r) ^ m
    have hw : (w : ZMod r) = b ^ (c ^ (e - 1)) := by
      dsimp only [w]
      rw [castPower hrN a _ _ hE]
      exact pow_mul (a : ZMod r) m (c ^ (e - 1))
    have hwc : (w : ZMod r) ^ c = 1 := by
      rw [← castPower hrN w _ _ hcb, hpower, Nat.cast_one]
    have hpw : c ^ e = c ^ (e - 1) * c := by
      calc
        c ^ e = c ^ ((e - 1) + 1) := by congr 1 <;> omega
        _ = _ := pow_succ _ _
    have hbF : b ^ (c ^ e) = 1 := by
      rw [hpw, pow_mul, ← hw, hwc]
    have hbsmall : b ^ (c ^ (e - 1)) ≠ 1 := by
      intro hb
      have hwone : (w : ZMod r) = 1 := hw.trans hb
      have hwpos : 0 < w := by
        by_contra! hwz
        have hwzero : w = 0 := by omega
        have hz : (0 : ZMod r) = 1 := by
          simpa only [hwzero, Nat.cast_zero] using hwone
        exact zero_ne_one hz
      have hsum := congrArg (fun x : ℕ => (x : ZMod r))
        (show w - 1 + 1 = w by omega)
      simp only [Nat.cast_add, Nat.cast_one, hwone] at hsum
      have hz : ((w - 1 : ℕ) : ZMod r) = 0 :=
        add_right_cancel (hsum.trans (zero_add (1 : ZMod r)).symm)
      have hrd : r ∣ w - 1 := by
        first
        | exact (ZMod.natCast_eq_zero_iff _ _).mp hz
        | exact?
      have hd := dvdEuclid 2200 r (w - 1) N hrd hrN
      rw [hg] at hd
      have hle := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hd
      have htwo := hr.two_le
      omega
    have horder : orderOf b ∣ c ^ e := orderOf_dvd_of_pow_eq_one hbF
    obtain ⟨i, hi, hiEq⟩ := (Nat.dvd_prime_pow hc).mp horder
    have hordEq : orderOf b = c ^ i := by
      first | exact hiEq | exact hiEq.symm
    have hie : i = e := by
      by_contra hne
      have hdi : orderOf b ∣ c ^ (e - 1) := by
        rw [hordEq]
        refine ⟨c ^ (e - 1 - i), ?_⟩
        rw [← pow_add]
        congr 1 <;> omega
      obtain ⟨j, hj⟩ := hdi
      apply hbsmall
      rw [hj, pow_mul, pow_orderOf_eq_one, one_pow]
    have hbne : b ≠ 0 := by
      intro hz
      have hcn : c ^ e ≠ 0 := pow_ne_zero _ hc.ne_zero
      rw [hz, zero_pow hcn] at hbF
      exact zero_ne_one hbF
    have hfermat : b ^ (r - 1) = 1 := by
      first
      | exact ZMod.pow_card_sub_one_eq_one hbne
      | exact?
    have hh := orderOf_dvd_of_pow_eq_one hfermat
    rw [hordEq, hie] at hh
    exact hh
  by_contra hn
  have hproper : ∃ j : ℕ, j < N ∧ j ∣ N ∧ j ≠ 1 := by
    by_contra! hh
    apply hn
    refine Nat.prime_def_lt.mpr ⟨hN, ?_⟩
    intro j
    exact hh j
  obtain ⟨j, hjN, hjd, hjone⟩ := hproper
  have hjpos : 0 < j := by
    by_contra! hz
    have hjz : j = 0 := by omega
    have hNz : N = 0 := by simpa [hjz] using hjd
    omega
  obtain ⟨r, hr, hrj⟩ := Nat.exists_prime_and_dvd hjone
  have hrt := hr.two_le
  have hrlt := Nat.le_of_dvd hjpos hrj
  have hrN : r ∣ N := dvd_trans hrj hjd
  obtain ⟨x, hx⟩ := hrule r hr hrN
  have hrx : r = f * x + 1 := by omega
  have hxpos : 1 ≤ x := by
    by_contra! hzero
    have hxz : x = 0 := by omega
    simp [hxz] at hrx
    omega
  obtain ⟨q, hprod⟩ := hrN
  have hq : 2 ≤ q := by
    by_contra! hq'
    have hh : q = 0 ∨ q = 1 := by omega
    rcases hh with hzero | hone
    · simp [hzero] at hprod
      omega
    · simp [hone] at hprod
      omega
  have hrem (v : ℕ) : (f * v + 1) % f = 1 := by
    rw [Nat.add_mod]
    simp [Nat.mod_eq_of_lt (show 1 < f by omega)]
  have hrmod : r % f = 1 := by rw [hrx, hrem]
  have hNmod : N % f = 1 := by
    rw [show N = f * m + 1 by omega, hrem]
  have hqmod : q % f = 1 := by
    have ht := congrArg (fun t : ℕ => t % f) hprod
    simpa [Nat.mul_mod r q f, hrmod, hNmod] using ht.symm
  let y := q / f
  have hqy : q = f * y + 1 := by
    have ht := Nat.mod_add_div q f
    rw [hqmod] at ht
    dsimp only [y]
    omega
  have hypos : 1 ≤ y := by
    by_contra! hzero
    have hyz : y = 0 := by omega
    simp [hyz] at hqy
    omega
  have hform : N = 1 + f * (x + y) + f ^ 2 * (x * y) := by
    rw [hprod, hrx, hqy]
    ring
  have hxy : 2 * (x * y) < f := by
    by_contra! hbad
    have hh := Nat.mul_le_mul_left (f ^ 2) hbad
    nlinarith only [hh, hform, hbound, Nat.zero_le (f * (x + y))]
  have hsumle : x + y ≤ x * y + 1 := by
    obtain ⟨i, hi⟩ : ∃ i : ℕ, x = i + 1 := ⟨x - 1, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j : ℕ, y = j + 1 := ⟨y - 1, by omega⟩
    rw [hi, hj]
    nlinarith only [Nat.zero_le (i * j)]
  have hsumlt : x + y < f := by omega
  have hmul : f * m = f * (x + y + f * (x * y)) := by
    calc
      f * m = N - 1 := hNm.symm
      _ = f * (x + y) + f ^ 2 * (x * y) := by omega
      _ = _ := by ring
  have hm : m = x + y + f * (x * y) := by
    first
    | exact Nat.eq_of_mul_eq_mul_left hfpos hmul
    | exact mul_left_cancel₀ (Nat.ne_of_gt hfpos) hmul
    | exact?
  have hmod : m % f = x + y := by
    rw [hm, Nat.add_mod]
    simp [Nat.mod_eq_of_lt hsumlt]
  have hdiv : m / f = x * y := by
    have ht := Nat.mod_add_div m f
    rw [hmod] at ht
    have hh : f * (m / f) = f * (x * y) := by omega
    first
    | exact Nat.eq_of_mul_eq_mul_left hfpos hh
    | exact mul_left_cancel₀ (Nat.ne_of_gt hfpos) hh
    | exact?
  obtain ⟨z, hz⟩ := squareGap x y
  have hsquare : D = z * z := by
    dsimp only [D]
    rw [hmod, hdiv, hz]
    omega
  by_cases hzd : z ≤ d
  · have hh := Nat.mul_le_mul hzd hzd
    omega
  · have hdz : d + 1 ≤ z := by omega
    have hh := Nat.mul_le_mul hdz hdz
    omega

private def Gold (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

private def Span (n len : ℕ) : Prop :=
  ∀ i : ℕ, i < len → Gold (n + 2 * i)

private def pairCheck (n p q c e a b d₁ d₂ : ℕ) : Bool :=
  decide (p + q = n) && cert p 2 352 a d₁ && cert q c e b d₂

private theorem checkedLeaf (n p q c e a b d₁ d₂ : ℕ)
    (hc : decide (Nat.Prime c) = true)
    (h : pairCheck n p q c e a b d₁ d₂ = true) : Span n 1 := by
  have hh : (p + q = n ∧ cert p 2 352 a d₁ = true) ∧ cert q c e b d₂ = true := by
    simpa only [pairCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
  intro i hi
  have hi0 : i = 0 := by omega
  subst i
  exact ⟨p, q, primeOfCert Nat.prime_two hh.1.2,
    primeOfCert (of_decide_eq_true hc) hh.2, by simpa using hh.1.1⟩

private theorem joinSpan (n l r : ℕ)
    (hl : Span n l) (hr : Span (n + 2 * l) r) : Span n (l + r) := by
  intro i hi
  by_cases h : i < l
  · exact hl i h
  · have heq : n + 2 * i = (n + 2 * l) + 2 * (i - l) := by omega
    rw [heq]
    exact hr (i - l) (by omega)

private def sievePrimes : Array ℕ := Id.run do
  let limit := 8192
  let mut live := Array.replicate limit true
  let mut primes := #[]
  for i in [2:limit] do
    if live[i]! then
      primes := primes.push i
      for j in [i*i:limit:i] do
        live := live.set! j false
  return primes

private def inverseOdd (a : ℕ) : ℕ := Id.run do
  let mut v := 1
  let mut bits := 1
  for _ in [:9] do
    bits := min 352 (2 * bits)
    let m := 2 ^ bits
    v := (v * (2 + m - (a * v) % m)) % m
  return v

private def getCert (n c e f : ℕ) : Option (ℕ × ℕ) := Id.run do
  let m := (n - 1) / f
  let E := m * c ^ (e - 1)
  for a in ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) do
    let w := modPower n a 1100 E
    if w == 1 then continue
    if modPower n w 1100 c != 1 then return none
    if euclid 2200 (w - 1) n == 1 then
      let u := m % f
      let D := u * u - 4 * (m / f)
      let d := Nat.sqrt D
      if d * d < D && D < (d + 1) * (d + 1) then
        return some (a, d)
      return none
  return none

private def search (small : Array ℕ) (n : ℕ) : Option (Array ℕ) := Id.run do
  let choices := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
  let some c := choices.find? (fun c => n % c != 1) | return none
  let fp : ℕ := 2 ^ 352
  let mut fq : ℕ := 1
  let mut e : ℕ := 0
  for _ in [:200] do
    if fq ≥ 2 ^ 200 then break
    fq := fq * c
    e := e + 1
  let step := fp * fq
  let q0 := 1 + fq * (((n - 2) * inverseOdd fq) % fp)
  let p0 := n - q0
  let mut roots : Array (ℕ × ℕ × ℕ) := #[]
  for l in small do
    if step % l != 0 then
      let inv := modPower l (step % l) 1100 (l - 2)
      let rp := ((p0 % l) * inv) % l
      let rq := ((l - q0 % l) * inv) % l
      roots := roots.push (l, rp, rq)
  let width := 32768
  for block in [:512] do
    let start := block * width
    let mut live := Array.replicate width true
    for (l, rp, rq) in roots do
      let shift := start % l
      for j in [(rp+l-shift)%l:width:l] do
        live := live.set! j false
      for j in [(rq+l-shift)%l:width:l] do
        live := live.set! j false
    for j in [:width] do
      if live[j]! then
        let q := q0 + step * (start + j)
        if q ≤ 2 || n ≤ q + 2 then continue
        let p := n - q
        let some (b, d₂) := getCert q c e fq | continue
        let some (a, d₁) := getCert p 2 352 fp | continue
        return some #[n, p, q, c, e, a, b, d₁, d₂]
  return none

open Lean Elab Tactic

private def buildProof (small : Array ℕ) (n : ℕ) : ℕ → IO Expr
  | 0 => do
    let some data := search small n
      | throw (IO.userError s!"No certificates found for {n}")
    let reflTrue := mkApp2 (mkConst ``Eq.refl [Level.one])
      (mkConst ``Bool) (mkConst ``Bool.true)
    return mkAppN (mkConst ``checkedLeaf)
      ((data.map mkRawNatLit).push reflTrue |>.push reflTrue)
  | depth + 1 => do
    let len := 2 ^ depth
    let left ← buildProof small n depth
    let right ← buildProof small (n + 2 * len) depth
    return mkAppN (mkConst ``joinSpan)
      #[mkRawNatLit n, mkRawNatLit len, mkRawNatLit len, left, right]

elab "prove_goldbach_seam_316" : tactic => do
  let proof ← liftIO (buildProof sievePrimes ((10 : ℕ) ^ 316 - 32768) 12)
  let goal ← getMainGoal
  goal.assign proof
  replaceMainGoal []

end Seam316

theorem Rfc11Top316LowerSeamExtension :
    (fun (lo hi : ℕ) => ∀ n : ℕ, lo≤n → n<hi → 2∣n →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n) (10^316-32768) (10^316-24576) := by
  have hcover : Seam316.Span ((10 : ℕ)^316 - 32768) 4096 := by
    prove_goldbach_seam_316
  intro n hlo hhi hEven
  have hbase : (32768 : ℕ) ≤ 10^316 := by decide
  have hEvenBase : 2 ∣ ((10 : ℕ)^316 - 32768) := by decide
  obtain ⟨j, hj⟩ := hEvenBase
  obtain ⟨k, hk⟩ := hEven
  have hi : k - j < 4096 := by omega
  have heq : (10 : ℕ)^316 - 32768 + 2 * (k - j) = n := by omega
  have result := hcover (k - j) hi
  rw [heq] at result
  exact result

end Conjectures.Goldbach
