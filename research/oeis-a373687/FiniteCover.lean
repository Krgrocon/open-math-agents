import PentagonalLifting

namespace PracticalPentagonal

open PracticalComplements

def pent (k : ℕ) := k*(3*k-1)/2

def representations (n : ℕ) : Prop :=
  ∃ m k j : ℕ, 0 < m ∧ practical m ∧ n = m + pent k + pent j

def unionBits {α : Type} (xs : List α) (f : α → ℕ) : ℕ :=
  xs.foldl (fun z x => z ||| f x) 0

theorem mem_unionBits {α : Type} (xs : List α) (f : α → ℕ) (i : ℕ) :
    (unionBits xs f).testBit i = true ↔ ∃ x ∈ xs, (f x).testBit i = true := by
  have fold (ys : List α) (a : ℕ) :
      (ys.foldl (fun z x => z ||| f x) a).testBit i = true ↔
        a.testBit i = true ∨ ∃ x ∈ ys, (f x).testBit i = true := by
    induction ys generalizing a with
    | nil => simp
    | cons y ys ih =>
      rw [List.foldl_cons, ih]
      simp only [Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
      aesop
  simpa [unionBits] using fold xs 0

def limit := 3500000
def mask := ((1 : ℕ) <<< (limit+1))-1
def dyadic (a : ℕ) : ℕ := 2^a

def practicalBits : ℕ := unionBits (List.range 22) fun a =>
  let m := dyadic a
  unionBits (List.range (min (2*m) (limit/m))) fun j => (1 : ℕ) <<< (m*(j+1))

theorem practicalBits_sound {n : ℕ} (h : practicalBits.testBit n = true) :
    0<n ∧ practical n := by
  obtain ⟨a,_,ha⟩ := (mem_unionBits _ _ _).mp h
  obtain ⟨j,hj,he⟩ := (mem_unionBits _ _ _).mp ha
  simp only [List.mem_range] at hj
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero] at he
  have eq : n = dyadic a * (j+1) := by omega
  have hm : practical (dyadic a) := by
    simpa only [dyadic, pow_zero, mul_one] using
      practical_base a 0 2 Nat.prime_two (by have := Nat.two_pow_pos a; omega)
  have hm0 : 0 < dyadic a := Nat.two_pow_pos _
  rw [eq]
  refine ⟨Nat.mul_pos hm0 (by omega), practical_mul_sigma hm hm0 (by omega) ?_⟩
  rw [show dyadic a = 2^a by rfl, sigma_two_pow]
  change j < min (2*2^a) (limit/2^a) at hj
  omega

def addPents (bits : ℕ) (count : ℕ) :=
  unionBits (List.range count) fun i => (bits <<< pent i) &&& mask

theorem addPents_sound {bits count n : ℕ} (h : (addPents bits count).testBit n = true) :
    ∃ k, ∃ v, bits.testBit v = true ∧ n = v + pent k := by
  obtain ⟨k,_,hk⟩ := (mem_unionBits _ _ _).mp h
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq] at hk
  exact ⟨k, n-pent k, hk.1.2, by omega⟩

def doubleBits := addPents (addPents practicalBits 1528) 10

theorem representations_of_bitmap
    (cert : doubleBits ||| 1 = mask) {n : ℕ} (hn : 0<n) (hu : n≤limit) :
    representations n := by
  have hm : mask.testBit n = true := by
    rw [mask, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  rw [← cert, Nat.testBit_or] at hm
  have h1 : (1:ℕ).testBit n = false := by
    cases h : (1:ℕ).testBit n <;> simp_all [Nat.testBit_one_eq_true_iff_self_eq_zero]
  simp [h1] at hm
  obtain ⟨j,u,hu',h1'⟩ := addPents_sound hm
  obtain ⟨k,m,hm',h2'⟩ := addPents_sound hu'
  obtain ⟨hpos,hp⟩ := practicalBits_sound hm'
  exact ⟨m,k,j,hpos,hp,by omega⟩

end PracticalPentagonal
