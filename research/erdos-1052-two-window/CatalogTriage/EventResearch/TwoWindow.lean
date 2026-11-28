import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import CatalogTriage.EventResearch.TwinSieve

namespace UnitaryWindow19423

set_option Elab.async false

def forced : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423}

/-- The three successor shapes from the small-prime classification. -/
def Shape (q z : ℕ) : Prop :=
  (q + 1 = 2 * z ∧ z % 3 = 1) ∨ (q + 1 = 4 * z ∧ z % 3 = 2) ∨
  (q + 3 = 4 * z ∧ z % 3 = 1)

private theorem abund_pair {a b : ℕ} (ha : 19423 < a) (hab : a < b)
    (h : ∏ p ∈ insert a (insert b forced), (p + 1) < 2 * ∏ p ∈ insert a (insert b forced), p) :
    140737488355328 * (a + 1) * (b + 1) < 140740892133313 * a * b := by
  have outside {p : ℕ} (hp : 19423 < p) : p ∉ forced := by
    simp only [forced, Finset.mem_insert, Finset.mem_singleton]
    omega
  have aout : a ∉ insert b forced := by simp [outside ha, Nat.ne_of_lt hab]
  have bout := outside (ha.trans hab)
  have e1 : ∏ p ∈ forced, (p + 1) = 10566546700345005834240 := by decide
  have e2 : ∏ p ∈ forced, p = 5283401127708738688395 := by decide
  rw [Finset.prod_insert aout, Finset.prod_insert bout, e1,
      Finset.prod_insert aout, Finset.prod_insert bout, e2] at h
  nlinarith only [h]

private theorem tail_primes {z : ℕ} (lo : 31012 ≤ z) (hi : z ≤ 31736) :
    ¬ (z.Prime ∧ (2*z-1).Prime ∧ (4*z-3).Prime) := by
  rintro ⟨p, q, r⟩
  have hit := List.all_eq_true.mp covers (z-31012) (List.mem_range.mpr (by omega))
  rw [show 31012+(z-31012)=z by omega] at hit
  obtain ⟨d, hd, h⟩ := List.any_eq_true.mp hit
  obtain ⟨dl, du⟩ := of_decide_eq_true (List.all_eq_true.mp trial_bounds d hd)
  have excludes {v : ℕ} (hv : v.Prime) (lt : d < v) (dv : v % d = 0) : False := by
    have := (Nat.dvd_prime hv).mp (Nat.dvd_of_mod_eq_zero dv)
    omega
  rcases of_decide_eq_true h with h | h | h
  · exact excludes p (by omega) h
  · exact excludes q (by omega) h
  · exact excludes r (by omega) h

theorem no_shared_witness {a b z : ℕ} (ha : 19423 < a) (hab : a < b) (hb : b < 126943)
    (hlo : 25000 ≤ z) (hz : z.Prime) (pa : a.Prime) (pb : b.Prime)
    (sa : Shape a z) (sb : Shape b z)
    (h : ∏ p ∈ insert a (insert b forced), (p + 1) < 2 * ∏ p ∈ insert a (insert b forced), p) : False := by
  obtain ⟨ea, eb⟩ : a + 1 = 2 * z ∧ b + 3 = 4 * z := by
    unfold Shape at sa sb
    omega
  have mass := abund_pair ha hab h
  have zlo : 31012 ≤ z := by
    by_contra! low
    have hmass : (140737488355328 : ℤ) * (a + 1) * (b + 1) < 140740892133313 * a * b := by exact_mod_cast mass
    have ia : (a : ℤ) = 2 * z - 1 := by omega
    have ib : (b : ℤ) = 4 * z - 3 := by omega
    rw [ia, ib] at hmass
    have left : 0 ≤ (31011 : ℤ) - z := by omega
    have right : 0 ≤ (z : ℤ) - 25000 := by omega
    nlinarith only [hmass, left, right, mul_nonneg left right]
  have bad := tail_primes zlo (by omega)
  rw [show 2*z-1 = a by omega, show 4*z-3 = b by omega] at bad
  exact bad ⟨hz, pa, pb⟩

private def weight (t : ℕ) : ℚ := 1 + 5 / (t : ℚ)

private theorem sub_budget {S T : Finset ℕ} (thin : ∏ z ∈ S, weight z ≤ 5001 / 5000)
    (sub : T ⊆ S) : ∏ z ∈ T, weight z ≤ 5001 / 5000 := by
  refine le_trans (Finset.prod_le_prod_of_subset_of_one_le sub (by intro p hp; unfold weight; positivity) ?_) thin
  intro p _ _
  unfold weight
  have : (0 : ℚ) ≤ 5 / (p : ℚ) := by positivity
  linarith

private theorem weight_anti {z B : ℕ} (hz : 0 < z) (hle : z ≤ B) : weight B ≤ weight z := by
  unfold weight
  gcongr

theorem third_prime_floor {S : Finset ℕ} (floorS : ∀ t ∈ S, 25000 ≤ t)
    (thin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    {x y t : ℕ} (hx : x ∈ S) (hy : y ∈ S) (ht : t ∈ S)
    (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t)
    (ux : x ≤ 63472) (uy : y ≤ 63472) : 117820 < t := by
  by_contra! le
  have bound := sub_budget (T := {x,y,t}) thin
    (Finset.insert_subset hx (Finset.insert_subset hy (Finset.singleton_subset_iff.mpr ht)))
  rw [Finset.prod_insert (by simp [hxy,hxt]), Finset.prod_pair hyt] at bound
  have pos {v} (hv : v ∈ S) : 0 < v := lt_of_lt_of_le (by decide : 0 < 25000) (floorS v hv)
  have wx := weight_anti (pos hx) ux
  have wy := weight_anti (pos hy) uy
  have wt := weight_anti (pos ht) le
  unfold weight at *
  have wt' := mul_le_mul wy wt (by positivity) (by positivity)
  have wall := mul_le_mul wx wt' (by positivity) (by positivity)
  norm_num at wall
  linarith only [wall, bound]

theorem at_most_one_with_seed {S : Finset ℕ} (floorS : ∀ t ∈ S, 25000 ≤ t)
    (primes : ∀ t ∈ S, t.Prime) (thin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    {t : ℕ} (ht : t ∈ S) (tl : 63472 < t) (tu : t ≤ 117820)
    {a b : ℕ} (ha : 19423 < a) (hab : a < b) (hb : b < 126943) (pa : a.Prime) (pb : b.Prime)
    (ca : ∃ x ∈ S, x ≤ 63472 ∧ Shape a x) (cb : ∃ y ∈ S, y ≤ 63472 ∧ Shape b y)
    (mass : ∏ p ∈ insert a (insert b forced), (p + 1) < 2 * ∏ p ∈ insert a (insert b forced), p) : False := by
  obtain ⟨x, hx, ux, sa⟩ := ca
  obtain ⟨y, hy, uy, sb⟩ := cb
  by_cases eq : x = y
  · subst y
    exact no_shared_witness ha hab hb (floorS x hx) (primes x hx) pa pb sa sb mass
  · exact (Nat.not_lt_of_ge tu) (third_prime_floor floorS thin hx hy ht eq (by omega) (by omega) ux uy)

end UnitaryWindow19423
#print axioms UnitaryWindow19423.no_shared_witness
#print axioms UnitaryWindow19423.third_prime_floor
#print axioms UnitaryWindow19423.at_most_one_with_seed
