import OMAReductions.R_Erdos1052_erdos_1052_R1
import CatalogTriage.EventResearch.TwoWindow

/-! Restrictions on the two-small-prime branch of the unitary-perfect equation. -/

namespace UnitaryWindow19423

/-- Strict abundance for a proper subset of the simple prime powers. -/
theorem simple_abundance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {A : Finset ℕ}
    (sub : A ⊆ n.primeFactors) (simple : ∀ p ∈ A, n.factorization p = 1)
    (other : (n.primeFactors \ A).Nonempty) : ∏ p ∈ A, (p + 1) < 2 * ∏ p ∈ A, p := by
  let g := fun p : ℕ => p ^ n.factorization p
  have product : ∏ p ∈ n.primeFactors, (g p + 1) = 2 * ∏ p ∈ n.primeFactors, g p := by
    calc
      _ = 2 * n := by simpa [g, Nat.add_comm] using OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
      _ = _ := congrArg (2 * ·) (Nat.prod_primeFactors_pow_factorization hn.2.ne')
  have nonzero {p} (hp : p ∈ n.primeFactors) : 0 < g p :=
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have inc : ∏ p ∈ n.primeFactors \ A, g p < ∏ p ∈ n.primeFactors \ A, (g p + 1) :=
    Finset.prod_lt_prod_of_nonempty (fun p hp => nonzero (Finset.mem_sdiff.mp hp).1)
      (fun p _ => Nat.lt_succ_self _) other
  have e1 : ∏ p ∈ A, (g p + 1) = ∏ p ∈ A, (p + 1) :=
    Finset.prod_congr rfl (fun p hp => by simp [g, simple p hp])
  have e2 : ∏ p ∈ A, g p = ∏ p ∈ A, p :=
    Finset.prod_congr rfl (fun p hp => by simp [g, simple p hp])
  rw [← Finset.prod_sdiff sub, ← Finset.prod_sdiff sub (f := g), e1, e2] at product
  have pos : 0 < ∏ p ∈ A, (p + 1) := Finset.prod_pos (fun p _ => Nat.succ_pos p)
  by_contra! contr
  have low := Nat.mul_le_mul_left (∏ p ∈ n.primeFactors \ A, g p) contr
  have high := Nat.mul_lt_mul_of_pos_right inc pos
  have impossible := lt_of_le_of_lt low high
  rw [product] at impossible
  simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using impossible

theorem exclude_same_source_in_n {n a b z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2 ∣ n) (ha : 19423 < a) (hab : a < b) (hb : b < 126943) (hlo : 25000 ≤ z)
    (pz : z.Prime) (pa : a.Prime) (pb : b.Prime)
    (sub : insert a (insert b forced) ⊆ n.primeFactors)
    (simple : ∀ p ∈ insert a (insert b forced), n.factorization p = 1)
    (sa : Shape a z) (sb : Shape b z) : False := by
  apply no_shared_witness ha hab hb hlo pz pa pb sa sb (simple_abundance hn sub simple ?_)
  refine ⟨2, Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,hn.2.ne'⟩,?_⟩⟩
  have nf : 2 ∉ forced := by decide
  simp only [Finset.mem_insert, nf, or_false]
  omega

/-- In the 16 times odd branch, the Fermat prime must occur at least twice. -/
theorem fermat_repeated {n k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2 ∣ n)
    (a16 : n.factorization 2 = 16 * (2 * k + 1)) (five : 5 ∣ n)
    (e5 : n.factorization 5 = 1) (three : ¬ 3 ^ 2 ∣ n) : 65537 ^ 2 ∣ n := by
  let term := fun p : ℕ => 1 + p ^ n.factorization p
  have balance : ∏ p ∈ n.primeFactors, term p = 2*n := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have two_mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two, hn.2.ne'⟩
  have seed : 65537 ∣ term 2 := by
    dsimp [term]
    rw [a16, pow_mul, Nat.add_comm]
    have odd : Odd (2*k+1) := ⟨k, by omega⟩
    have div := odd.nat_add_dvd_pow_add_pow (2^16) 1
    simpa using div
  have qdiv : 65537 ∣ n := by
    have d := seed.trans (Finset.dvd_prod_of_mem term two_mem)
    rw [balance] at d
    exact (show Nat.Coprime 65537 2 by decide).dvd_of_dvd_mul_left d
  have qp : Nat.Prime 65537 := by norm_num1
  by_contra he
  have h1 := (qp.dvd_iff_one_le_factorization hn.2.ne').mp qdiv
  have h2 : ¬ 2 ≤ n.factorization 65537 := fun h => he ((qp.pow_dvd_iff_le_factorization hn.2.ne').mpr h)
  have eq : n.factorization 65537 = 1 := by omega
  have subset : ({5,65537} : Finset ℕ) ⊆ n.primeFactors := by
    exact Finset.insert_subset (Nat.mem_primeFactors.mpr ⟨by norm_num, five, hn.2.ne'⟩)
      (Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨qp,qdiv,hn.2.ne'⟩))
  have d : 9 ∣ ∏ p ∈ ({5,65537} : Finset ℕ), term p := by
    rw [Finset.prod_pair (by decide : (5:ℕ) ≠ 65537)]
    simp only [term, e5, eq, pow_one]
    decide
  have full : 9 ∣ ∏ p ∈ n.primeFactors, term p := by
    rw [← Finset.prod_sdiff subset]
    exact dvd_mul_of_dvd_right d _
  rw [balance] at full
  exact three ((show Nat.Coprime 9 2 by decide).dvd_of_dvd_mul_left full)

theorem exclude_pair_at_sixteen_times_odd {n k a b : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (two : 2 ∣ n) (five : 5 ∣ n)
    (e5 : n.factorization 5 = 1) (three : ¬ 3 ^ 2 ∣ n)
    (a16 : n.factorization 2 = 16 * (2 * k + 1))
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (floorS : ∀ z ∈ S, 25000 ≤ z)
    (thin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (ha : 19423 < a) (hab : a < b) (hb : b < 126943) (pa : a.Prime) (pb : b.Prime)
    (sub : insert a (insert b forced) ⊆ n.primeFactors)
    (simple : ∀ p ∈ insert a (insert b forced), n.factorization p = 1)
    (ca : ∃ x ∈ S, x ≤ 63472 ∧ Shape a x) (cb : ∃ y ∈ S, y ≤ 63472 ∧ Shape b y) : False := by
  have seed : 65537 ∈ S := (hS _).mpr ⟨by norm_num1,by decide,fermat_repeated hn two a16 five e5 three⟩
  apply at_most_one_with_seed floorS (fun t ht => ((hS t).mp ht).1) thin seed (by decide) (by decide)
    ha hab hb pa pb ca cb (simple_abundance hn sub simple ?_)
  refine ⟨2, Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,hn.2.ne'⟩,?_⟩⟩
  have nf : 2 ∉ forced := by decide
  simp only [Finset.mem_insert, nf, or_false]
  omega

end UnitaryWindow19423
#print axioms UnitaryWindow19423.simple_abundance
#print axioms UnitaryWindow19423.exclude_same_source_in_n
#print axioms UnitaryWindow19423.fermat_repeated
#print axioms UnitaryWindow19423.exclude_pair_at_sixteen_times_odd
