import CatalogTriage.A336431.Closure.Singletons.Core
import CatalogTriage.A336431.Closure.UniversalTail.Count

namespace HeptagonalSingletons

open OMA.S_oeis_a336431 HeptagonalAnnulus PracticalComplements.FiniteProof

def valueMask : List ℕ → ℕ
  | [] => 0
  | x::xs => 2^x ||| valueMask xs

theorem bit_mem {n : ℕ} {xs : List ℕ} (h : (valueMask xs).testBit n = true) : n ∈ xs := by
  induction xs with
  | nil => simp [valueMask] at h
  | cons x xs ih =>
    simp only [valueMask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (ih h)

abbrev PracticalMask (M : ℕ) : Prop :=
  ∀ t : ℕ, M.testBit t = true → 0 < t ∧ PracticalComplements.practical t

theorem union_practical {a b : ℕ} (ha : PracticalMask a) (hb : PracticalMask b) :
    PracticalMask (a ||| b) := by
  intro t h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  exact h.elim (ha t) (hb t)

def goodChains (ds : List (ℕ × List ℕ)) : Bool :=
  ds.all fun (t,l) => decide (0 < t) && chain t 0 0 l

theorem practical_mask {ds : List (ℕ × List ℕ)} (h : goodChains ds = true) :
    PracticalMask (valueMask (ds.map Prod.fst)) := by
  intro t ht
  obtain ⟨⟨u,l⟩,hu,he⟩ := List.mem_map.mp (bit_mem ht)
  change u = t at he
  subst u
  have hh := List.all_eq_true.mp h (t,l) hu
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  exact ⟨hh.1,chain_practical hh.1 hh.2⟩

def shifted (M : ℕ) (k : ℤ) := M <<< (G k).toNat

private theorem shifted_witness {M n : ℕ} {k : ℤ} (hM : PracticalMask M)
    (h : (shifted M k).testBit n = true) : witness n k := by
  simp only [shifted, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ht,pt⟩ := hM _ h.2
  have hk : 0 ≤ G k := (abs_nonneg k).trans (abs_le_heptagonal k)
  refine ⟨n-(G k).toNat,ht,pt,?_⟩
  omega

/-- The first word records any shift. The second records intersections of distinct shifts. -/
def multiplicity (M : ℕ) : List ℤ → ℕ × ℕ
  | [] => (0,0)
  | k::ks =>
    let (one,two) := multiplicity M ks
    (shifted M k ||| one,(shifted M k &&& one) ||| two)

private theorem mult_sound {M n : ℕ} (hM : PracticalMask M) {ks : List ℤ} (hn : ks.Nodup) :
    ((multiplicity M ks).1.testBit n = true → ∃ x ∈ ks, witness n x) ∧
    ((multiplicity M ks).2.testBit n = true →
      ∃ x y : ℤ, x ≠ y ∧ witness n x ∧ witness n y) := by
  induction ks with
  | nil => simp [multiplicity]
  | cons k ks ih =>
    obtain ⟨hk,ht⟩ := List.nodup_cons.mp hn
    obtain ⟨hs,hd⟩ := ih ht
    constructor
    · intro h
      simp only [multiplicity, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ⟨k,by simp,shifted_witness hM h⟩
      · obtain ⟨x,hx,hw⟩ := hs h
        exact ⟨x,List.mem_cons_of_mem _ hx,hw⟩
    · intro h
      simp only [multiplicity, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true,
        Bool.and_eq_true] at h
      rcases h with ⟨h1,h2⟩ | h
      · obtain ⟨y,hy,hw⟩ := hs h2
        exact ⟨k,y,fun he => hk (he ▸ hy),shifted_witness hM h1,hw⟩
      · exact hd h

theorem two_of_mask {M n : ℕ} {ks : List ℤ} (hM : PracticalMask M) (hd : ks.Nodup)
    (hit : (multiplicity M ks).2.testBit n = true) : TwoPractical n := by
  obtain ⟨x,y,hxy,⟨t,ht,pt,ex⟩,⟨u,hu,pu,ey⟩⟩ := (mult_sound hM hd).2 hit
  refine ⟨x,y,t,u,hxy,?_,ht,hu,pt,pu,ex,ey⟩
  rintro rfl
  exact hxy (G_injective (by omega))

theorem universe_covered {w : ℕ} {xs : List ℕ} {M n : ℕ}
    (complete : ((valueMask xs ||| M) % 2^w) = 2^w-1)
    (small : n < w) (unlisted : n ∉ xs) : M.testBit n = true := by
  have h := congrArg (fun v : ℕ => v.testBit n) complete
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    decide_eq_true small, Bool.true_and] at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact (unlisted (bit_mem h)).elim
  · exact h

end HeptagonalSingletons
