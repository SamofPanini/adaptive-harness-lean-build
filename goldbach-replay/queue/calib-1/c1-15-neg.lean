import Mathlib

-- The binary expansion and splitting arguments follow the registered LinnikTwelveBinaryBridge.
namespace ShortBridgeAux
lemma rep_two_pow : ∀ (c M : ℕ), M < 2 ^ c →
    ∃ (k : ℕ) (f : Fin k → ℕ), k ≤ c ∧ M = ∑ j : Fin k, 2 ^ (f j) ∧ (k = c → M = 2 ^ c - 1) := by
  intro c
  induction c with
  | zero =>
    intro M hM
    simp only [pow_zero] at hM
    have hM0 : M = 0 := by omega
    subst hM0
    refine ⟨0, Fin.elim0, le_rfl, ?_, ?_⟩
    · simp
    · intro _; simp
  | succ c ih =>
    intro M hM
    by_cases h : M < 2 ^ c
    · obtain ⟨k, f, hk, hsum, hkc⟩ := ih M h
      exact ⟨k, f, by omega, hsum, fun hk' => absurd hk' (by omega)⟩
    · have hMge : 2 ^ c ≤ M := by omega
      have hpow : 2 ^ (c + 1) = 2 ^ c * 2 := by ring
      have hM' : M - 2 ^ c < 2 ^ c := by omega
      obtain ⟨k, f, hk, hsum, hkc⟩ := ih (M - 2 ^ c) hM'
      refine ⟨k + 1, Fin.snoc f c, by omega, ?_, ?_⟩
      · have hMeq : M = (M - 2 ^ c) + 2 ^ c := by omega
        rw [hMeq, hsum, Fin.sum_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      · intro hk1
        have hk' : k = c := by omega
        have h1 := hkc hk'
        omega


lemma split_step {k : ℕ} (f : Fin k → ℕ) (h : ∃ i, 1 ≤ f i) :
    ∃ g : Fin (k + 1) → ℕ, ∑ i : Fin k, 2 ^ (f i + 1) = ∑ i : Fin (k + 1), 2 ^ (g i + 1) := by
  obtain ⟨i₀, hi₀⟩ := h
  let g : Fin k → ℕ := fun j => if j = i₀ then f i₀ - 1 else f j
  refine ⟨Fin.snoc g (f i₀ - 1), ?_⟩
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hsplit : ∑ i : Fin k, 2 ^ (f i + 1) =
      2 ^ (f i₀ + 1) + ∑ i ∈ Finset.univ.erase i₀, 2 ^ (f i + 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hgsum : ∑ i : Fin k, 2 ^ (g i + 1) =
      2 ^ (f i₀) + ∑ i ∈ Finset.univ.erase i₀, 2 ^ (f i + 1) := by
    have hins : (Finset.univ : Finset (Fin k)) = insert i₀ (Finset.univ.erase i₀) :=
      (Finset.insert_erase (Finset.mem_univ i₀)).symm
    conv_lhs => rw [hins]
    rw [Finset.sum_insert (by simp)]
    have hg₀ : g i₀ = f i₀ - 1 := by simp [g]
    rw [hg₀, Nat.sub_add_cancel hi₀]
    congr 1
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hne : x ≠ i₀ := (Finset.mem_erase.mp hx).1
    simp only [g, hne, ↓reduceIte]
  have hlast : 2 ^ (f i₀ - 1 + 1) = 2 ^ (f i₀) := by rw [Nat.sub_add_cancel hi₀]
  have hdouble : 2 ^ (f i₀ + 1) = 2 ^ (f i₀) + 2 ^ (f i₀) := by ring
  rw [hgsum, hlast, hsplit, hdouble]
  omega


lemma pad (K : ℕ) : ∀ (m k : ℕ), k + m = K → ∀ (f : Fin k → ℕ),
    2*K ≤ ∑ i : Fin k, 2 ^ (f i + 1) →
    ∃ a : Fin K → ℕ, ∑ i : Fin k, 2 ^ (f i + 1) = ∑ i : Fin K, 2 ^ (a i + 1) := by
  intro m
  induction m with
  | zero =>
    intro k hk f _
    have hkK : k = K := by omega
    subst hkK
    exact ⟨f, rfl⟩
  | succ m ih =>
    intro k hk f hT
    have hkLt : k < K := by omega
    have hex : ∃ i, 1 ≤ f i := by
      by_contra h
      have hall : ∀ i, f i = 0 := fun i => by have := not_exists.mp h i; omega
      have hconst : ∑ i : Fin k, 2 ^ (f i + 1) = 2 * k := by
        have h2 : ∀ i : Fin k, 2 ^ (f i + 1) = 2 := fun i => by rw [hall i]; rfl
        rw [Finset.sum_congr rfl (fun i _ => h2 i), Finset.sum_const, Finset.card_univ]
        simp
        ring
      omega
    obtain ⟨g, hg⟩ := split_step f hex
    obtain ⟨a, ha⟩ := ih (k + 1) (by omega) g (by omega)
    exact ⟨a, hg.trans ha⟩


end ShortBridgeAux

theorem Conjectures.Goldbach.LinnikShortIntervalBridge :
∀ (K : ℕ) (C X₀ X₁ : ℝ), 0 < C → 1 ≤ X₀ → (∀ X : ℝ, X₀ ≤ X → X ≤ X₁ → ∃ n : ℕ, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + C * Real.log X ^ 2 ∧ Even n ∧ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) → ∀ N : ℕ, Even N → X₀ ≤ (N : ℝ) - (2 ^ (K + 1) - 2) → (N : ℝ) - (2 ^ (K + 1) - 2) ≤ X₁ → C * Real.log (N : ℝ) ^ 2 ≤ 2 ^ (K + 1) - 2 - 2 * (K : ℝ) → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin K → ℕ, N = p + q + ∑ i : Fin K, 2 ^ (a i + 1) := by
  intro K C X₀ X₁ hC hX hgold N he hlow hhigh hcut
  let B : ℝ := (2:ℝ)^(K+1)-2
  let X := (N:ℝ)-B
  have hX1 : 1≤X := hX.trans hlow
  have hnon : 0≤B := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1≤K+1 by omega)
    dsimp only [B];norm_num at h;linarith
  have hXN : X≤N := sub_le_self _ hnon
  obtain ⟨n,hxl,hux,hen,p,q,hp,hq,hpq⟩ := hgold X hlow hhigh
  have hlog : Real.log X≤Real.log N := Real.log_le_log (by linarith) hXN
  have hlog2 := pow_le_pow_left₀ (Real.log_nonneg hX1) hlog 2
  have hh : (n:ℝ)+2*(K:ℝ)≤N := by
    change C*Real.log (N:ℝ)^2≤B-2*(K:ℝ) at hcut
    dsimp only [X] at hux
    linarith only [hux,mul_le_mul_of_nonneg_left hlog2 hC.le,hcut]
  have hnat : n+2*K ≤ N := by exact_mod_cast hh
  have hnN : n≤N := by omega
  have heDiff : Even (N-n) := by rw [Nat.even_iff] at he hen ⊢;omega
  obtain ⟨t,ht⟩ := heDiff
  have hNsum : N = n+2*t := by omega
  have hsplit : (2:ℝ)^(K+1)=2*(2:ℝ)^K := by rw [pow_succ];ring
  have htupper : t<2^K := by
    have hr : (t:ℝ)+1≤(2:ℝ)^K := by
      have hNe : (N:ℝ)=n+2*(t:ℝ) := by exact_mod_cast hNsum
      dsimp only [X,B] at hxl
      linarith only [hNe,hxl,hsplit]
    exact_mod_cast (by exact lt_of_lt_of_le (by linarith : (t:ℝ)<(t:ℝ)+1) hr : (t:ℝ)<(2:ℝ)^K)
  obtain ⟨k,f,hk,hs,_⟩ := ShortBridgeAux.rep_two_pow K t htupper
  have heq : 2*t=∑ i,2^(f i+1) := by
    rw [hs,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _;rw [pow_succ,mul_comm]
  obtain ⟨a,ha⟩:=ShortBridgeAux.pad K (K-k) k (by omega) f (by omega)
  exact ⟨p,q,hp,hq,a,by omega⟩
