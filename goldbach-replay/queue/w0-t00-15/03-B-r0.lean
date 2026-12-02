import Conjectures.Goldbach.Rfc11Top316TailThrough32768

theorem Conjectures.Goldbach.Rfc11Top316LowerSeamExtension :
    (fun (lo hi : ℕ) => ∀ n : ℕ, lo ≤ n → n < hi → 2 ∣ n →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)
      (10^316 - 32768) (10^316 - 24576) :=
  Conjectures.Goldbach.Rfc11Top316TailThrough32768
