# Formal statement

Within namespace `PrescribedCarries396`, the modulus `M` abbreviates `2431 * Nat.factorial 18`. The following is the literal type of the verified theorem.

```lean
theorem finite_prime_window {m : ℕ} (p e : Fin m → ℕ) (index : Fin m → Fin 18)
    (hp : ∀ a, (p a).Prime) (hb : ∀ a, 18 < p a)
    (huniq : Function.Injective p) (he : ∀ a, 0 < e a) (B lower : ℕ) :
    ∃ t ≥ lower, let n := M*(t+1)-1
      (∀ a, let q := M/((index a).val+1)*(t+1)-1
            p a ∈ q.primeFactors ∧ q.factorization (p a) = e a) ∧
      ∀ i ∈ Finset.range 18, let q := M/(i+1)*(t+1)-1
         ∀ r ∈ q.primeFactors, (r ≤ B ∨ ∃ a, p a = r) →
          q.factorization r ≤ ((Finset.Ico 1 (Nat.log r (n+n)+1)).filter
            fun a => r^a ≤ n%r^a+n%r^a).card
```
