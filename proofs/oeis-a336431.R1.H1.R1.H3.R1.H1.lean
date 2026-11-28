import OMAReductions.R_oeis_a336431_R1_H1_R1_H3_R1

namespace HeptagonalAnnulus

/-- Divisor sum of an integer supported on 2 and 5. -/
def smoothSigma (e f : ℕ) : ℕ := (2^(e+1)-1)*((5^(f+1)-1)/4)

/-- The normalized phase lies in a valid signed interval, translated by a multiple of 2q. -/
def TailArc (lo hi A F : ℕ) (x : ℝ) : Prop :=
  ∃ (e f r : ℕ) (j : ℤ), 2≤e ∧ e≤A ∧ f≤F ∧
    5*hi^2+3*r ≤ 5*r^2+2*(2^e*5^f)*(smoothSigma e f+1) ∧
    (r:ℝ) ≤ |x-2*((2^e*5^f:ℕ):ℝ)*(j:ℝ)| ∧
    |x-2*((2^e*5^f:ℕ):ℝ)*(j:ℝ)| ≤ ((lo-1:ℕ):ℝ)

/-- The finite seed band covers all real phases of its common period. -/
def TailBand (lo hi A F : ℕ) : Prop :=
  ∀ x : ℝ, 0≤x → x≤2*((2^A*5^F:ℕ):ℝ) → TailArc lo hi A F x

end HeptagonalAnnulus

namespace HeptagonalAnnulus.Sweep

structure Row where
  step : ℤ
  left : ℤ
  right : ℤ
deriving Repr, DecidableEq

abbrev Hole := ℤ × ℤ

/-- An interval covers this phase and all its translates by the current period. -/
def Good (W : ℝ → Prop) (P l r : ℤ) : Prop :=
  ∀ x : ℝ, (l:ℝ) ≤ x → x < (r:ℝ) → ∀ j : ℤ, W (x+(P*j:ℤ))

def SoundRow (W : ℝ → Prop) (P : ℤ) (s : Row) : Prop :=
  ∀ j : ℤ, Good W P (s.left+s.step*j) (s.right+s.step*j)

def tip (s : Row) (x : ℤ) : ℤ :=
  let j := (x-s.left)/s.step
  if s.left+s.step*j ≤ x then s.right+s.step*j else x

def nextStart (s : Row) (x : ℤ) : ℤ :=
  s.left+s.step*((x-s.left)/s.step+1)

def reach (x : ℤ) : List Row → ℤ
  | [] => x
  | s::ss => max (tip s x) (reach x ss)

def nextEdge (x stop : ℤ) : List Row → ℤ
  | [] => stop
  | s::ss => min (nextStart s x) (nextEdge x stop ss)

theorem good_empty {W P l r} (h : r ≤ l) : Good W P l r := by
  intro x hx hr
  exact False.elim ((not_lt_of_ge hx) (lt_of_lt_of_le hr (by exact_mod_cast h)))

theorem reach_good {W P x ss} (hs : ∀ s∈ss, SoundRow W P s) :
    Good W P x (reach x ss) := by
  induction ss with
  | nil => exact good_empty le_rfl
  | cons s ss ih =>
    intro z hz hz' j
    change z < ((max (tip s x) (reach x ss):ℤ):ℝ) at hz'
    rw [Int.cast_max, lt_max_iff] at hz'
    rcases hz' with ha|hb
    · by_cases h : s.left+s.step*((x-s.left)/s.step) ≤ x
      · simp only [tip, h, if_true] at ha
        apply hs s (by simp) ((x-s.left)/s.step) z _ ha j
        exact le_trans (by exact_mod_cast h) hz
      · simp only [tip, h, if_false] at ha
        exact False.elim ((not_lt_of_ge hz) ha)
    · exact ih (fun u hu => hs u (by simp [hu])) z hz hb j

/-- Each gap in the output is deferred to the next power of five. -/
def scan (ss : List Row) : ℕ → ℤ → ℤ → Option (List Hole)
  | 0, x, stop => if stop ≤ x then some [] else none
  | n+1, x, stop =>
    if stop ≤ x then some [] else
    let far := reach x ss
    if x < far then scan ss n far stop else
    let cut := nextEdge x stop ss
    if x < cut then (scan ss n cut stop).map ((x,cut)::·) else none

theorem scan_good {W P ss} (hs : ∀ s∈ss, SoundRow W P s)
    (n : ℕ) {x stop gaps} (hscan : scan ss n x stop = some gaps)
    (hg : ∀ z ∈ gaps, Good W P z.1 z.2) : Good W P x stop := by
  induction n generalizing x gaps with
  | zero =>
    simp only [scan] at hscan
    split at hscan
    next h => exact good_empty h
    next => contradiction
  | succ n ih =>
    simp only [scan] at hscan
    split at hscan
    next h => exact good_empty h
    next h =>
      split at hscan
      next hf =>
        intro y hxy hys j
        by_cases hfront : y < (reach x ss:ℝ)
        · exact reach_good hs y hxy hfront j
        · exact ih hscan hg y (le_of_not_gt hfront) hys j
      next hf =>
        split at hscan
        next hc =>
          cases hnext : scan ss n (nextEdge x stop ss) stop with
          | none => simp [hnext] at hscan
          | some tail =>
            simp only [hnext, Option.map_some, Option.some.injEq] at hscan
            subst gaps
            intro y hxy hys j
            by_cases hcut : y < (nextEdge x stop ss:ℝ)
            · exact hg (x,nextEdge x stop ss) (by simp) y hxy hcut j
            · exact ih hnext (fun z hz => hg z (by simp [hz])) y (le_of_not_gt hcut) hys j
        next => contradiction

def cover (fuel : ℕ) : List (List Row) → ℤ → ℤ → ℤ → Bool
  | [], _, l, r => decide (r ≤ l)
  | ss::rest, P, l, r =>
    match scan ss fuel l r with
    | none => false
    | some holes =>
      holes.all fun z => (List.range 5).all fun j =>
        cover fuel rest (5*P) (z.1+(j:ℤ)*P) (z.2+(j:ℤ)*P)

def SoundBanks (W : ℝ → Prop) : ℤ → List (List Row) → Prop
  | _, [] => True
  | P, ss::rest => (∀ s∈ss, SoundRow W P s) ∧ SoundBanks W (5*P) rest

theorem cover_good {W fuel} (banks : List (List Row)) {P l r}
    (hs : SoundBanks W P banks) (hc : cover fuel banks P l r = true) :
    Good W P l r := by
  induction banks generalizing P l r with
  | nil => exact good_empty (by simpa [cover] using hc)
  | cons ss rest ih =>
    simp only [cover] at hc
    cases hscan : scan ss fuel l r with
    | none => simp [hscan] at hc
    | some holes =>
      simp only [hscan, List.all_eq_true, List.mem_range] at hc
      apply scan_good hs.1 fuel hscan
      intro z hz x hxl hxr m
      let j := (m%5).toNat
      have hj : (j:ℤ) = m%5 := by dsimp [j]; omega
      have hj5 : j<5 := by omega
      have decomp : m = (j:ℤ)+5*(m/5) := by omega
      have h := ih hs.2 (hc z hz j hj5) (x+((j:ℤ)*P:ℤ))
      have hl : ((z.1+(j:ℤ)*P:ℤ):ℝ) ≤ x+((j:ℤ)*P:ℤ) := by push_cast; linarith
      have hr : x+((j:ℤ)*P:ℤ) < ((z.2+(j:ℤ)*P:ℤ):ℝ) := by push_cast; linarith
      have hw := h hl hr (m/5)
      convert hw using 1
      push_cast
      have hm : (m:ℝ) = (j:ℝ)+5*(↑(m/5):ℝ) := by exact_mod_cast decomp
      rw [hm]
      ring

theorem all_real {W P} (hP : 0 < P) (h : Good W P 0 P) (x : ℝ) : W x := by
  let m : ℤ := ⌊x/(P:ℝ)⌋
  have hp : 0 < (P:ℝ) := by exact_mod_cast hP
  have hlow : (m:ℝ)*(P:ℝ) ≤ x := (le_div_iff₀ hp).mp (Int.floor_le _)
  have hhigh : x < ((m:ℝ)+1)*(P:ℝ) := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  have hw := h (x-(m:ℝ)*P) (by norm_num; linarith) (by linarith) m
  convert hw using 1
  push_cast
  ring

end HeptagonalAnnulus.Sweep

namespace HeptagonalAnnulus.Sweep

def period (e f : ℕ) : ℤ := ((2*(2^e*5^f):ℕ):ℤ)

def admiss (hi e f r : ℕ) : Prop :=
  5*hi^2+3*r ≤ 5*r^2+2*(2^e*5^f)*(smoothSigma e f+1)

instance (hi e f r) : Decidable (admiss hi e f r) := inferInstanceAs (Decidable (_ ≤ _))

def inner (hi e f : ℕ) : ℕ :=
  let target := 5*hi^2-2*(2^e*5^f)*(smoothSigma e f+1)
  if target=0 then 0 else
    let r := (3+Nat.sqrt (9+20*target))/10
    if admiss hi e f r then r else r+1

def pieces (lo hi A F f e : ℕ) : List Row :=
  let r := inner hi e f
  let out := lo-1
  if 2≤e ∧ e≤A ∧ f≤F ∧ admiss hi e f r ∧ r≤out then
    if r=0 then [⟨period e f,-(out:ℤ),out⟩] else
      [⟨period e f,r,out⟩,⟨period e f,-(out:ℤ),-(r:ℤ)⟩]
  else []

private theorem interval_row {lo hi A F f e r : ℕ} {l u : ℤ}
    (he : 2≤e) (hA : e≤A) (hf : f≤F) (hr : admiss hi e f r)
    (habs : ∀ w : ℝ, (l:ℝ) ≤ w → w ≤ (u:ℝ) →
        (r:ℝ) ≤ |w| ∧ |w| ≤ ((lo-1:ℕ):ℝ)) :
    SoundRow (TailArc lo hi A F) (period A f) ⟨period e f,l,u⟩ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hA
  have hp : period A f = period e f * (2^d:ℤ) := by
    rw [hd]
    unfold period
    push_cast
    rw [pow_add]
    ring
  intro j x hxl hxu m
  change ((l + period e f*j:ℤ):ℝ) ≤ x at hxl
  change x < ((u + period e f*j:ℤ):ℝ) at hxu
  have hw := habs (x-((period e f*j:ℤ):ℝ))
    (by push_cast at *; linarith) (by push_cast at *; linarith)
  refine ⟨e,f,r,j+2^d*m,he,hA,hf,hr,?_⟩
  have ident : x+↑(period A f*m) - 2*((2^e*5^f:ℕ):ℝ)*(↑(j+2^d*m:ℤ):ℝ)
      = x-↑(period e f*j) := by
    rw [hp]
    unfold period
    push_cast
    ring
  rw [ident]
  exact hw

theorem pieces_sound {lo hi A F f e : ℕ} {s : Row} (hs : s ∈ pieces lo hi A F f e) :
    SoundRow (TailArc lo hi A F) (period A f) s := by
  unfold pieces at hs
  dsimp only at hs
  split at hs
  next h =>
    obtain ⟨he,hA,hf,hr,_⟩ := h
    split at hs
    next hzero =>
      simp only [List.mem_singleton] at hs
      subst s
      apply interval_row he hA hf hr
      intro w hl hu
      rw [hzero]
      constructor
      · simpa only [Nat.cast_zero] using (abs_nonneg w)
      · exact abs_le.mpr ⟨by simpa using hl, by simpa using hu⟩
    next hnonzero =>
      simp at hs
      rcases hs with rfl|rfl
      · apply interval_row he hA hf hr
        intro w hl hu
        have hpos : 0 ≤ w := le_trans (Nat.cast_nonneg (inner hi e f)) (by simpa using hl)
        rw [abs_of_nonneg hpos]
        exact ⟨by simpa using hl, by simpa using hu⟩
      · apply interval_row he hA hf hr
        intro w hl hu
        have hneg : w ≤ 0 := by push_cast at hu; have := (inner hi e f).cast_nonneg (α:=ℝ); linarith
        rw [abs_of_nonpos hneg]
        push_cast at *
        constructor <;> linarith
  next => simp at hs

def rows (lo hi A F f : ℕ) : List Row :=
  (List.range (A+1)).flatMap (pieces lo hi A F f)

def banks (lo hi A F : ℕ) : ℕ → ℕ → List (List Row)
  | _, 0 => []
  | f, n+1 => rows lo hi A F f :: banks lo hi A F (f+1) n

theorem banks_sound (lo hi A F f count : ℕ) :
    SoundBanks (TailArc lo hi A F) (period A f) (banks lo hi A F f count) := by
  induction count generalizing f with
  | zero => trivial
  | succ n ih =>
    constructor
    · intro s hs
      obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hs
      exact pieces_sound he
    · have h : 5*period A f = period A (f+1) := by
        unfold period
        push_cast
        rw [pow_succ]
        ring
      rw [h]
      exact ih (f+1)

def bandCheck (fuel lo hi A F : ℕ) : Bool :=
  cover fuel (banks lo hi A F 0 (F+1)) (period A 0) 0 (period A 0)

theorem bandCheck_sound {fuel lo hi A F : ℕ} (h : bandCheck fuel lo hi A F = true) :
    TailBand lo hi A F := by
  have hp : 0 < period A 0 := by unfold period; positivity
  have hcover := cover_good _ (banks_sound lo hi A F 0 (F+1)) h
  intro x _ _
  exact all_real hp hcover x

end HeptagonalAnnulus.Sweep

namespace HeptagonalAnnulus.Sweep

abbrev Lookup := ℕ → Option Row
abbrev Tape := List ℕ

def choice (lookup : Lookup) (b : ℕ) (x stop : ℤ) : Bool × ℤ :=
  if b=255 then (false,stop) else
  match lookup (b%128) with
  | none => (true,x)
  | some s =>
    if b<128 then (true,tip s x) else (false,min stop (nextStart s x))

theorem choice_good {W P look} (h : ∀ i s, look i = some s → SoundRow W P s)
    (b x stop) (hc : (choice look b x stop).1=true) :
    Good W P x (choice look b x stop).2 := by
  by_cases hb : b=255
  · simp [choice,hb] at hc
  cases hs : look (b%128) with
  | none => simpa [choice,hb,hs] using (good_empty (W:=W) (P:=P) (l:=x) le_rfl)
  | some s =>
    by_cases hb' : b<128
    · simp only [choice,hb,if_false,hs,hb',if_true]
      intro z hz hz' j
      have hgood := reach_good (W:=W) (P:=P) (x:=x) (ss:=[s])
        (by intro s' hs'; simp only [List.mem_singleton] at hs'; subst s'; exact h _ _ hs)
      exact hgood z hz (lt_of_lt_of_le hz' (by exact_mod_cast (le_max_left (tip s x) (reach x [])))) j
    · simp [choice,hb,hs,hb'] at hc

def codedScan (look : Lookup) : ℕ → ℤ → ℤ → Tape → Option (List Hole × Tape)
  | 0, x, stop, tape => if stop ≤ x then some ([],tape) else none
  | n+1, x, stop, tape =>
    if stop ≤ x then some ([],tape) else
    match tape with
    | [] => none
    | code::rest =>
      let act := choice look code x stop
      if x < act.2 then
        (codedScan look n act.2 stop rest).map fun (holes,more) =>
          (if act.1 then holes else (x,act.2)::holes,more)
      else none

theorem codedScan_good {W P look} (h : ∀ i s, look i=some s → SoundRow W P s)
    (n) {x stop tape gaps more} (hc : codedScan look n x stop tape = some (gaps,more))
    (hg : ∀ z∈gaps, Good W P z.1 z.2) : Good W P x stop := by
  induction n generalizing x tape gaps more with
  | zero =>
    by_cases he : stop ≤ x
    · exact good_empty he
    · simp [codedScan,he] at hc
  | succ n ih =>
    by_cases he : stop ≤ x
    · exact good_empty he
    cases tape with
    | nil => simp [codedScan,he] at hc
    | cons b tail =>
      let act := choice look b x stop
      by_cases hp : x<act.2
      · change x < (choice look b x stop).2 at hp
        simp only [codedScan,he,if_false,hp,if_true] at hc
        cases hn : codedScan look n act.2 stop tail with
        | none => simp [act] at hn; simp [hn] at hc
        | some out =>
          obtain ⟨holes,rest⟩ := out
          change codedScan look n (choice look b x stop).2 stop tail = _ at hn
          simp only [hn,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hc
          obtain ⟨hlist,_⟩ := hc
          intro y hxy hys j
          cases ha : act.1 with
          | false =>
            change (choice look b x stop).1 = false at ha
            simp only [ha,Bool.false_eq_true,if_false] at hlist
            subst gaps
            by_cases hcut : y < (act.2:ℝ)
            · exact hg (x,act.2) (by simp [act]) y hxy hcut j
            · exact ih hn (fun z hz => hg z (by simp [hz])) y (le_of_not_gt hcut) hys j
          | true =>
            change (choice look b x stop).1 = true at ha
            simp only [ha,if_true] at hlist
            subst gaps
            by_cases hcut : y < (act.2:ℝ)
            · exact choice_good h b x stop ha y hxy hcut j
            · exact ih hn hg y (le_of_not_gt hcut) hys j
      · have hn : ¬x < (choice look b x stop).2 := hp
        simp [codedScan,he,hn] at hc

def traverse {α : Type} (run : α → Tape → Option Tape) : List α → Tape → Option Tape
  | [], tape => some tape
  | x::xs, tape => (run x tape).bind (traverse run xs)

theorem traverse_mem {α : Type} {run : α → Tape → Option Tape} {xs : List α} {input output}
    (h : traverse run xs input = some output) {z} (hz : z∈xs) :
    ∃ a b, run z a = some b := by
  induction xs generalizing input with
  | nil => simp at hz
  | cons x xs ih =>
    simp only [traverse] at h
    cases hn : run x input with
    | none => simp [hn] at h
    | some next =>
      simp only [hn,Option.bind_some] at h
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ⟨_,_,hn⟩
      · exact ih h hz

def children (P : ℤ) (holes : List Hole) : List Hole :=
  holes.flatMap fun z => (List.range 5).map fun (j : ℕ) => (z.1+(j:ℤ)*P,z.2+(j:ℤ)*P)

theorem lift_hole {W P holes z} (hz : z∈holes)
    (h : ∀ c ∈ children P holes, Good W (5*P) c.1 c.2) : Good W P z.1 z.2 := by
  intro x hxl hxr m
  let j := (m%5).toNat
  have hj : (j:ℤ) = m%5 := by dsimp [j]; omega
  have hj5 : j<5 := by omega
  have decomp : m = (j:ℤ)+5*(m/5) := by omega
  have hmem : (z.1+(j:ℤ)*P,z.2+(j:ℤ)*P) ∈ children P holes :=
    List.mem_flatMap.mpr ⟨z,hz,List.mem_map.mpr ⟨j,List.mem_range.mpr hj5,rfl⟩⟩
  have hh := h _ hmem (x+((j:ℤ)*P:ℤ))
    (by change ((z.1+(j:ℤ)*P:ℤ):ℝ) ≤ _; push_cast; linarith)
    (by change _ < ((z.2+(j:ℤ)*P:ℤ):ℝ); push_cast; linarith) (m/5)
  convert hh using 1
  push_cast
  have hm : (m:ℝ) = (j:ℝ)+5*(↑(m/5):ℝ) := by exact_mod_cast decomp
  rw [hm]
  ring

def codedCover (fuel : ℕ) : List Lookup → ℤ → Hole → Tape → Option Tape
  | [], _, z, tape => if z.2≤z.1 then some tape else none
  | look::rest, P, z, tape =>
    (codedScan look fuel z.1 z.2 tape).bind fun (holes,more) =>
      traverse (codedCover fuel rest (5*P)) (children P holes) more

def SoundLookups (W : ℝ → Prop) : ℤ → List Lookup → Prop
  | _, [] => True
  | P, look::rest => (∀ i s, look i=some s → SoundRow W P s) ∧ SoundLookups W (5*P) rest

theorem codedCover_good {W fuel} (looks : List Lookup) {P z tape more}
    (hs : SoundLookups W P looks) (hc : codedCover fuel looks P z tape = some more) :
    Good W P z.1 z.2 := by
  induction looks generalizing P z tape more with
  | nil =>
    by_cases h : z.2≤z.1
    · exact good_empty h
    · simp [codedCover,h] at hc
  | cons look rest ih =>
    simp only [codedCover] at hc
    cases hscan : codedScan look fuel z.1 z.2 tape with
    | none => simp [hscan] at hc
    | some out =>
      obtain ⟨holes,left⟩ := out
      simp only [hscan,Option.bind_some] at hc
      apply codedScan_good hs.1 fuel hscan
      intro u hu
      apply lift_hole (W:=W) (P:=P) hu
      intro child hchild
      obtain ⟨i,o,ho⟩ := traverse_mem hc hchild
      exact ih hs.2 ho

def lookup (lo hi A F f i : ℕ) : Option Row :=
  (pieces lo hi A F f (i/2))[i%2]?

def lookups (lo hi A F : ℕ) : ℕ → ℕ → List Lookup
  | _, 0 => []
  | f, n+1 => lookup lo hi A F f :: lookups lo hi A F (f+1) n

private theorem lookups_sound (lo hi A F f count : ℕ) :
    SoundLookups (TailArc lo hi A F) (period A f) (lookups lo hi A F f count) := by
  induction count generalizing f with
  | zero => trivial
  | succ n ih =>
    constructor
    · intro i s hs
      change (pieces lo hi A F f (i/2))[i%2]? = some s at hs
      exact pieces_sound (List.mem_of_getElem? hs)
    · have h : 5*period A f = period A (f+1) := by unfold period; push_cast; rw [pow_succ]; ring
      rw [h]
      exact ih (f+1)

def tapeCheck (fuel lo hi A F : ℕ) (tape : Tape) : Bool :=
  (codedCover fuel (lookups lo hi A F 0 (F+1)) (period A 0) (0,period A 0) tape).isSome

theorem tapeCheck_sound {fuel lo hi A F tape} (h : tapeCheck fuel lo hi A F tape=true) :
    TailBand lo hi A F := by
  obtain ⟨more,hm⟩ := Option.isSome_iff_exists.mp h
  have hcover := codedCover_good _ (lookups_sound lo hi A F 0 (F+1)) hm
  have hp : 0 < period A 0 := by unfold period; positivity
  intro x _ _
  exact all_real hp hcover x

def bytes : ℕ → ℕ → Tape
  | 0, _ => []
  | n+1, packed => (packed%256)::bytes n (packed/256)

end HeptagonalAnnulus.Sweep

namespace HeptagonalAnnulus.JoinedSeeds
open Sweep

private theorem soundLook (lo hi A F f count : ℕ) :
    SoundLookups (TailArc lo hi A F) (period A f) (lookups lo hi A F f count) := by
  induction count generalizing f with
  | zero => trivial
  | succ n ih =>
    constructor
    · intro i s hs
      change (pieces lo hi A F f (i/2))[i%2]? = some s at hs
      exact pieces_sound (List.mem_of_getElem? hs)
    · have h : 5*period A f = period A (f+1) := by unfold period; push_cast; rw [pow_succ]; ring
      rw [h]
      exact ih (f+1)

/-- The sweep actually covers every real phase, including all integer translates of its period. -/
theorem all_of_tape {fuel lo hi A F : ℕ} {tape : Tape}
    (h : tapeCheck fuel lo hi A F tape = true) : ∀ x : ℝ, TailArc lo hi A F x := by
  obtain ⟨more,hm⟩ := Option.isSome_iff_exists.mp h
  have all := codedCover_good _ (soundLook lo hi A F 0 (F+1)) hm
  exact all_real (by unfold period; positivity : 0 < period A 0) all

/-- A smaller radial band and higher allowed exponents preserve every certified witness. -/
theorem subband {lo hi A F l h a f : ℕ} (all : ∀ x : ℝ, TailArc lo hi A F x)
    (hl : lo ≤ l) (hh : h ≤ hi) (ha : A ≤ a) (hf : F ≤ f) : TailBand l h a f := by
  intro x _ _
  obtain ⟨e,g,r,j,he,hA,hF,hs,hr,ht⟩ := all x
  refine ⟨e,g,r,j,he,hA.trans ha,hF.trans hf,?_,hr,?_⟩
  · exact (Nat.add_le_add_right (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hh 2)) _).trans hs
  · exact ht.trans (by exact_mod_cast Nat.sub_le_sub_right hl 1)

end HeptagonalAnnulus.JoinedSeeds

namespace HeptagonalAnnulus.JoinedSeeds


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large00 : ∀ x : ℝ, TailArc 60620 60826 16 3 x :=
  all_of_tape (fuel:=9) (tape:=Sweep.bytes 240 0x1c1c1812121212101494171818161212121212ff171818ff19971818121210121216961517ff1c1c1c1a181812121212121212121212ff1090101212121212921718181212121212ff1012121212ff16ff17971c161212121212ff171818101212121216961212121212ff15171818ff18981c1c1c181818121012121214941212121212ff171818161212121212ff17ff19971c181212121212ff1212121210ff1618181212121212ff1312121212101212121210ff11911618ff16961c1c1c1c18141212121212ff171818ff1818161212121212ff171818161212121212ff1517ff18981c1cff1e9e219b20a01f9b)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed002 : TailBand 60620 60826 18 4 :=
  subband large00 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large01 : ∀ x : ℝ, TailArc 60800 61031 16 3 x :=
  all_of_tape (fuel:=9) (tape:=Sweep.bytes 250 0x1c1c181212121210ff171818161212121212ff171818ff19971818121210121216961212121212ff1517ff1c1c1c1a181812121212121212121212ff1090101212121212921718181212121212ff1012121212ff16ff17971c161212121212ff171818101212121216961212121212ff15171818ff18981c1c1c181818121012121214941212121212ff171818161212121212ff17ff19971c181212121212ff1212121210ff1618181212121212ff1312121212101212121212ff11911618ff16961c1c1c1c18121212121014941212121212ff171818ff1818161212121212ff171818161212121212ff17ff18981c1cff1e9e219b20a01f9b)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed003 : TailBand 60800 61000 18 4 :=
  subband large01 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed004 : TailBand 60817 61028 18 4 :=
  subband large01 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed005 : TailBand 60825 61031 18 4 :=
  subband large01 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large02 : ∀ x : ℝ, TailArc 61000 61200 16 3 x :=
  all_of_tape (fuel:=11) (tape:=Sweep.bytes 286 0x1c1c181212121210ff171818161212121212ff171818ff19951818121210121216961212121212ff1517ff1c1c1c1a181812121212121212121212ff1090101212121212921718181212121212ff1012121212ff1618181212121212ff1012121212ff16ff179516961c161212121212ff171818101212121216961212121212ff15171818ff18981c1c1c181818121012121214941212121212ff171818161212121212ff17ff19951c181212121212ff1212121210ff1718181212121212ff1212121210ff1618181212121212ff1312121212101212121212ff11911618ff179516961c1c1c1c18121212121014941212121212ff171818ff1818161212121212ff171818161212121212ff17ff18981c1cff1e1b9b219b20a01a1f9b)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed006 : TailBand 61000 61200 18 4 :=
  subband large02 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large03 : ∀ x : ℝ, TailArc 61200 61447 16 3 x :=
  all_of_tape (fuel:=13) (tape:=Sweep.bytes 318 0x1c1c181212121210ff171818161212121212ff171818ff19971818121210121216961212121212ff1517ff1c1c1c1a18181212121212ff1217ff1c1c1c1a181812121212121212121212ff1090101212121212921718181212121212ff1012121212ff1618181212121212ff1012121212ff16ff179716961c161212121212ff171818101212121216961212121212ff15171818ff18981c1c1c181818121012121214941212121212ff171818161212121212ff17ff19971c181212121212ff1212121210ff1718181212121212ff1212121210ff1618181212121212ff1312121212101212121212ff11911618ff179716961c1c1c1c18131212121212ff1618ff1c1c1c1c18121212121014941212121212ff171818ff1818161212121212ff171818161212121212ff17ff18981c1cff1e9e1b9b219b20a01a9a1f9b)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed009 : TailBand 61200 61400 18 4 :=
  subband large03 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed010 : TailBand 61235 61440 18 4 :=
  subband large03 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed011 : TailBand 61236 61447 18 4 :=
  subband large03 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large04 : ∀ x : ℝ, TailArc 61446 61657 16 3 x :=
  all_of_tape (fuel:=13) (tape:=Sweep.bytes 256 0x1c1c181212121210ff171818ff191818121210121216961212121212ff1517ff1c1c1c1a18181212121212ff1217ff1c1c1c1c181812121212121212121212ff1090101212121212921718181212121212ff10121212121012121212ff119116ff1716961c101212121216961212121212ff1517181818981c1c1c181818121012121214941212121212ff17ff191c1812121212121212121212ff10901212121210ff1718181212121212ff1312121212101212121212ff11911618ff1716961c1c1c1c18131212121212ff1618ff1c1c1c1c18121212121014941212121212ff171818ff1818161212121212ff1718981c1cff1e9e1b9b219b20a01a9a1f9b)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed014 : TailBand 61446 61657 18 4 :=
  subband large04 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large05 : ∀ x : ℝ, TailArc 61600 61800 16 3 x :=
  all_of_tape (fuel:=13) (tape:=Sweep.bytes 258 0x1c1c181212121210ff171818ff19181812121012121612921212121212ff1517ff1c1c1c1a18181212121212ff1217ff1c1c1c1c181812121212121212121212ff10901012121212ff1718181212121212ff10121212121012121212ff119116ff1716961c10121212121612921212121212ff1517181818981c1c1c181818121012121214941212121212ff1317ff191c1812121212121212121212ff10901212121210ff1718181212121212ff12121212101212121212ff11911618ff1716961c1c1c1c18131212121212ff1618ff1c1c1c1c18121212121014941212121212ff13171818ff1818161212121212ff1718981c1cff1e9e1b9b219b20a01a9a1f9b)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed015 : TailBand 61600 61800 18 4 :=
  subband large05 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large06 : ∀ x : ℝ, TailArc 75571 77250 14 4 x :=
  all_of_tape (fuel:=3) (tape:=Sweep.bytes 71 0x1c1c120e0e0e0e0eff1314140c0e0e0e0e12920e0e0e0e0eff11131414ff14941818181414140e0c0e0e0e10900e0e0e0e0eff131414120e0e0e0e0eff13ff15951c991c1c1cff)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed021 : TailBand 75571 75776 18 4 :=
  subband large06 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed022 : TailBand 75600 75800 18 4 :=
  subband large06 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed023 : TailBand 75682 76171 17 4 :=
  subband large06 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed035 : TailBand 76000 76250 18 4 :=
  subband large06 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed036 : TailBand 76021 76284 18 4 :=
  subband large06 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed037 : TailBand 76032 76288 18 4 :=
  subband large06 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed038 : TailBand 76126 76337 18 4 :=
  subband large06 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed039 : TailBand 76171 76659 17 4 :=
  subband large06 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed049 : TailBand 76500 76750 18 4 :=
  subband large06 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed050 : TailBand 76504 76773 18 4 :=
  subband large06 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed051 : TailBand 76544 76800 18 4 :=
  subband large06 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed053 : TailBand 76546 76809 18 4 :=
  subband large06 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed056 : TailBand 76659 77148 17 4 :=
  subband large06 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed066 : TailBand 77000 77250 18 4 :=
  subband large06 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large07 : ∀ x : ℝ, TailArc 77148 78250 14 4 x :=
  all_of_tape (fuel:=5) (tape:=Sweep.bytes 63 0x1c1c1c1c1c1c1c0c0e0e0e0e120e8e0e0e0e0e0eff1113141414941818181414140e0e0e0e0e10900e0e0e0e0eff0f13ff15ff1c1c1c1c1c1c1cff1d9d1c9c)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed071 : TailBand 77148 77636 17 4 :=
  subband large07 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed082 : TailBand 77500 77750 18 4 :=
  subband large07 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed086 : TailBand 77594 77857 18 4 :=
  subband large07 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed089 : TailBand 77636 78125 17 4 :=
  subband large07 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed098 : TailBand 78000 78250 18 4 :=
  subband large07 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large08 : ∀ x : ℝ, TailArc 78125 78750 14 4 x :=
  all_of_tape (fuel:=5) (tape:=Sweep.bytes 63 0x1c1c1c1c1c1c1c0c0e0e0e0e120e8e0e0e0e0e0eff1113141414941818181414140e0e0e0e0e10900e0e0e0e0eff0f13ff15ff1c1c1c1c1c1c1cff1d9d1c9c)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed104 : TailBand 78125 78613 17 4 :=
  subband large08 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed110 : TailBand 78381 78644 18 4 :=
  subband large08 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed111 : TailBand 78383 78652 18 4 :=
  subband large08 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed115 : TailBand 78500 78750 18 4 :=
  subband large08 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large09 : ∀ x : ℝ, TailArc 78613 79101 14 4 x :=
  all_of_tape (fuel:=5) (tape:=Sweep.bytes 63 0x1c1c1c1c1c1c1c0c0e0e0e0e120e8e0e0e0e0e0eff1113141414941818181414140e0e0e0e0e10900e0e0e0e0eff0f13ff15ff1c1c1c1c1c1c1cff1d9d1c9c)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed118 : TailBand 78613 79101 17 4 :=
  subband large09 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large10 : ∀ x : ℝ, TailArc 79000 79250 14 4 x :=
  all_of_tape (fuel:=9) (tape:=Sweep.bytes 73 0x1c1c1c1c1c1c1c1c1c1c1c1c0c0e0e0e0e120e8e0e0e0e0e0eff131414ff1818181414140e0e0e0e0eff0e0e0e0e0eff0f13ffff1c1c1c1c1a1c1c1c1c1c1c1cff1a9a1d9b1c9c1b9b)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed131 : TailBand 79000 79250 18 4 :=
  subband large10 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large11 : ∀ x : ℝ, TailArc 79167 79430 14 4 x :=
  all_of_tape (fuel:=9) (tape:=Sweep.bytes 73 0x1c1c1c1c1c1c1c1c1c1c1c1c0c0e0e0e0e120e8e0e0e0e0e0eff131414ff1818181414140e0e0e0e0eff0e0e0e0e0eff0f13ffff1c1c1c1c1c1c1c1c1c1c1c1cff1a9a1d9b1c9c1b9b)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed136 : TailBand 79167 79430 18 4 :=
  subband large11 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large12 : ∀ x : ℝ, TailArc 80076 80640 14 4 x :=
  all_of_tape (fuel:=5) (tape:=Sweep.bytes 133 0x1818140f0e10100eff100e0f0f0eff0f1414ff14140f0e0c100eff10100e0f0eff12ff18ff1a1d1d1d1c1c1d1d0c100e0f0e0e8e0e0f0e1010ff121414ff181818141414100e0f0e10ff0f0e100e0fff0fffff1c1c1d1d1c1c18140f0e10100eff100e0f0f0eff1414ff14140f0e0c100e0e8e10100e0f0eff12ff18181c1b97ff1d9d1c9c)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed140 : TailBand 80076 80282 18 4 :=
  subband large12 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed141 : TailBand 80078 80566 17 4 :=
  subband large12 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed150 : TailBand 80320 80640 18 4 :=
  subband large12 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large13 : ∀ x : ℝ, TailArc 80500 80810 14 4 x :=
  all_of_tape (fuel:=9) (tape:=Sweep.bytes 145 0x1818140f0e10100eff100e0f0f0eff0f1414ff14140f0e0c100eff10100e0f0eff12ff18ff1d1d1c1c1a1d1d1d1c1c1d1d0c100e0f0e0e8e0e0f0e1010ff121414ff181818141414100e0f0e10ff0f0e100e0fff0fffff1c1c1d1d1c1c1c1b1d1d1c1c18140f0e10100eff100e0f0f0eff1414ff14140f0e0c100e0e8e10100e0f0eff12ff1818ffff1a9a1d9b1c9c1b9b)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed155 : TailBand 80500 80750 18 4 :=
  subband large13 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed158 : TailBand 80566 80810 17 4 :=
  subband large13 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large14 : ∀ x : ℝ, TailArc 94482 96191 12 5 x :=
  all_of_tape (fuel:=3) (tape:=Sweep.bytes 138 0x1818181818ff181818181818180e0a0a0a0a0aff0f1010ff101414141010100c0a0a0a0a0affffff1818ff19991818060a0a0a0a0e8e0a0a0a0a0aff0d0f101010901414141010100a080a0a0a0c8c0a0a0a0a0aff0fff11ff1818ff1818080a0a0a0aff0d0f1010ff14141410100e0a0a0a0a0aff0f1191ff18181818161818ff18981818161818ffff)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed160 : TailBand 94482 94726 17 5 :=
  subband large14 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed161 : TailBand 94726 95214 17 5 :=
  subband large14 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed162 : TailBand 95214 95703 17 5 :=
  subband large14 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed163 : TailBand 95703 96191 17 5 :=
  subband large14 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large15 : ∀ x : ℝ, TailArc 96191 97167 12 5 x :=
  all_of_tape (fuel:=3) (tape:=Sweep.bytes 118 0x1818181818ff18181818181818101414141010100c0a0a0a0a0affffff1818ff19991818080a0a0a0a0e0a8a0a0a0a0a0aff0d0f101010901414141010100a080a0a0a0c8c0a0a0a0a0aff0b0fff11ff1818ff1818080a0a0a0aff0d0f1010ff14141411ff18181818161818ff18981818181818ffff)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed164 : TailBand 96191 96679 17 5 :=
  subband large15 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed165 : TailBand 96679 97167 17 5 :=
  subband large15 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large16 : ∀ x : ℝ, TailArc 97167 98144 12 5 x :=
  all_of_tape (fuel:=3) (tape:=Sweep.bytes 118 0x1818181818ff18181818181818101414141010100c0a0a0a0a0affffff1818ff19991818080a0a0a0a0e0a8a0a0a0a0a0aff0d0f101010901414141010100a0a0a0a0a0c8c0a0a0a0a0aff0b0fff11ff1818ff1818080a0a0a0aff0d0f1010ff14141411ff18181818161818ff18981818181818ffff)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed166 : TailBand 97167 97656 17 5 :=
  subband large16 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed167 : TailBand 97656 98144 17 5 :=
  subband large16 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large17 : ∀ x : ℝ, TailArc 98144 98632 12 5 x :=
  all_of_tape (fuel:=3) (tape:=Sweep.bytes 132 0x18181818181818181818ff169618181818181818101414141010100c0a0a0a0a0affffff1818ff19971818080a0a0a0a0e0a8a0a0a0a0a0aff0d0f101010901414141010100a0a0a0a0a0c8c0a0a0a0a0aff0b0fff11ff1818ff1818080a0a0a0aff0d0f1010ff14141411ff18181818161818ff189818181618181818181818ff1797ff)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed168 : TailBand 98144 98632 17 5 :=
  subband large17 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large18 : ∀ x : ℝ, TailArc 98632 98876 12 5 x :=
  all_of_tape (fuel:=3) (tape:=Sweep.bytes 88 0x18181818181818181818ff16961818181818ff191818080a0a0a0a0e0a8a0a0a0a0a0aff0f1010ff1414141010100a0a0a0a0aff0a0a0a0a0aff0b0fffff18181997181818161818189818181618181818181818ff1797ff)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed169 : TailBand 98632 98876 17 5 :=
  subband large18 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large19 : ∀ x : ℝ, TailArc 98876 99120 12 5 x :=
  all_of_tape (fuel:=3) (tape:=Sweep.bytes 88 0x18181818181818181818ff16961818181818ff191818080a0a0a0a0e0a8a0a0a0a0a0aff0f1010ff1414141010100a0a0a0a0aff0a0a0a0a0aff0b0fffff18181997181818161818189818181618181818181818ff1797ff)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed170 : TailBand 98876 99120 17 5 :=
  subband large19 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large20 : ∀ x : ℝ, TailArc 100097 100341 12 5 x :=
  all_of_tape (fuel:=5) (tape:=Sweep.bytes 96 0x18181818181818181818ff16961818181818ff18181818181818080c0a0b0a0a8a0a0b0a0c0cff0e1010ff1414141010100c0a0b0a0cff0b0a0c0a0bff0bffff18181818141818ff199718981818161818ff18181818181818181818ff1797ff)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed171 : TailBand 100097 100341 17 5 :=
  subband large20 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large21 : ∀ x : ℝ, TailArc 102498 102761 12 2 x :=
  all_of_tape (fuel:=4) (tape:=Sweep.bytes 43 0x16191918181696161919191818ff19191918181919161818ff191898191916181817ff1919181817ff17ff)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed172 : TailBand 102498 102761 18 4 :=
  subband large21 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large22 : ∀ x : ℝ, TailArc 102538 103026 12 5 x :=
  all_of_tape (fuel:=4) (tape:=Sweep.bytes 85 0x17191918181619191818ff9714141210100b090a0c0aff0d0eff1416961919191818ff19191918181919161818ff1918981919161814100c0c0a0b080aff1010ff141414189817ff19191818171919181817ff96ff)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed174 : TailBand 102538 103026 17 5 :=
  subband large22 (by decide) (by decide) (by decide) (by decide)

end HeptagonalAnnulus.JoinedSeeds

namespace HeptagonalAnnulus.JoinedSeeds


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large23 : ∀ x : ℝ, TailArc 103026 103270 12 5 x :=
  all_of_tape (fuel:=4) (tape:=Sweep.bytes 101 0x17191918181619191818ff179714141210100b090a0c0a0b090a0c0aff08880d0eff1416961919191818ff19191918181919161818ff1918981919161814100c0c0a0b090a0c0a0b080aff09891010ff141414189817ff19191818171919181817ff1696ff)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed177 : TailBand 103026 103270 17 5 :=
  subband large23 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large24 : ∀ x : ℝ, TailArc 118163 121093 17 6 x :=
  all_of_tape (fuel:=9) (tape:=Sweep.bytes 336 0x1e1e181414141414ff191a1a1b9b1a1a1414121414189810100706060708ff0c0c080cff100708060608ff0c0b0a0cff0cff141414141797191a9a1e1e1e1c1a1a1414141414ff10100b0a0c0708060608ff0cff10090c0b0708060604ff0cffff1214141414ff18ff1e181414141414ff191a1a12141414141898141414100b0a0c0608070806ff0cff0c1010080c0708070606ff0c0cffff141797191a1aff1a9a1e1e1e1a1a1a140c0b0708060604ff0c09ff10100c0708060608ff0c0b0a0d8d10ff141414ff161414141414ff191a1a181414141414ff19ff1b9b1e1a141414140c0708070606ff0c0c08ff100c0608070806ff0c0b0aff10101491ff1414141412ff181aff1e1e1e1e1a141414140c0b0a0c0608070806ff0d8d100c090c0b0604070806ffff1010ffff161414141414ff191a1aff1b1a1a181414141414ff19ff1a1e1eff20a0239f22a2219f)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed178 : TailBand 118163 118651 17 6 :=
  subband large24 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed179 : TailBand 118651 119140 17 6 :=
  subband large24 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed180 : TailBand 119140 119628 17 6 :=
  subband large24 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed181 : TailBand 119628 120116 17 6 :=
  subband large24 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed182 : TailBand 120116 120604 17 6 :=
  subband large24 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed183 : TailBand 120604 121093 17 6 :=
  subband large24 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large25 : ∀ x : ℝ, TailArc 120913 121280 17 3 x :=
  all_of_tape (fuel:=9) (tape:=Sweep.bytes 192 0x1e1e181414141414ff191a1a1b971a1a1414121414189817191a9a1e1e1e1c1a1a1414141414ff12141414141494191a1a1414141414ff1214141414ff18ff19971e181414141414ff191a1a1214141414189817191a1aff1a9a1e1e1e1a1a1a161414141414ff191a1a181414141414ff19ff1b971e1a1414141414ff1414141412ff181a1a1414141414ff151414141412ff181aff18981e1e1e1e1a161414141414ff191a1aff1b1a1a181414141414ff19ff1a1e1eff20a0239d22a2219d)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed185 : TailBand 120913 121242 18 4 :=
  subband large25 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed186 : TailBand 120960 121280 18 4 :=
  subband large25 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large26 : ∀ x : ℝ, TailArc 121467 122069 17 3 x :=
  all_of_tape (fuel:=9) (tape:=Sweep.bytes 250 0x1e1e1a1414141412ff191a1a181414141414ff191a1aff1b991a1a141412141418981414141414ff1719ff1e1e1e1c1a1a14141414141414141414ff129212141414141494191a1a1414141414ff1214141414ff18ff19991e181414141414ff191a1a121414141418981414141414ff17191a1aff1a9a1e1e1e1a1a1a141214141416961414141414ff191a1a181414141414ff19ff1b991e1a1414141414ff1414141412ff181a1a1414141414ff1514141414121414141414ff1393181aff18981e1e1e1e1a141414141216961414141414ff191a1aff1a1a181414141414ff191a1a181414141414ff19ff1a9a1e1eff20a0239d22a2219d)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed199 : TailBand 121467 121803 18 4 :=
  subband large26 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed202 : TailBand 121581 122069 17 3 :=
  subband large26 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large27 : ∀ x : ℝ, TailArc 122240 122560 17 3 x :=
  all_of_tape (fuel:=11) (tape:=Sweep.bytes 286 0x1e1e1a1414141412ff191a1a181414141414ff191a1aff1b971a1a141412141418981414141414ff1719ff1e1e1e1c1a1a14141414141414141414ff129212141414141494191a1a1414141414ff1214141414ff181a1a1414141414ff1214141414ff18ff199718981e181414141414ff191a1a121414141418981414141414ff17191a1aff1a9a1e1e1e1a1a1a141214141416961414141414ff191a1a181414141414ff19ff1b971e1a1414141414ff1414141412ff191a1a1414141414ff1414141412ff181a1a1414141414ff1514141414121414141414ff1393181aff199718981e1e1e1e1a141414141216961414141414ff191a1aff1a1a181414141414ff191a1a181414141414ff19ff1a9a1e1eff201d9d239d22a21c219d)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed221 : TailBand 122240 122560 18 4 :=
  subband large27 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large28 : ∀ x : ℝ, TailArc 122557 123046 17 3 x :=
  all_of_tape (fuel:=13) (tape:=Sweep.bytes 318 0x1e1e1a1414141412ff191a1a181414141414ff191a1aff1b991a1a141412141418981414141414ff1719ff1e1e1e1c1a1a1414141414ff1419ff1e1e1e1c1a1a14141414141414141414ff129212141414141494191a1a1414141414ff1214141414ff181a1a1414141414ff1214141414ff18ff199918981e181414141414ff191a1a121414141418981414141414ff17191a1aff1a9a1e1e1e1a1a1a141214141416961414141414ff191a1a181414141414ff19ff1b991e1a1414141414ff1414141412ff191a1a1414141414ff1414141412ff181a1a1414141414ff1514141414121414141414ff1393181aff199918981e1e1e1e1a151414141414ff181aff1e1e1e1e1a141414141216961414141414ff191a1aff1a1a181414141414ff191a1a181414141414ff19ff1a9a1e1eff20a01d9d239d22a21c9c219d)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed229 : TailBand 122557 123046 17 3 :=
  subband large28 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large29 : ∀ x : ℝ, TailArc 123480 123816 17 3 x :=
  all_of_tape (fuel:=13) (tape:=Sweep.bytes 270 0x1e1e1a1414141412ff191a1aff1b1a1a14141214141814941414141414ff1719ff1e1e1e1c1a1a1414141414ff1014141414149419ff1e1e1e1e1a1a14141414141414141414ff12921214141414ff191a1a1414141414ff12141414141414141414ff139318ff1918981e12141414141814941414141414ff17191a1a1a9a1e1e1e1a1a1a141214141416961414141414ff1519ff1b1e1a14141414141414141414ff12921414141412ff191a1a1414141414ff14141414121414141414ff1393181aff1918981e1e1e1e1a1414141414ff151414141414ff181aff1e1e1e1e1a141414141216961414141414ff15191a1aff1a1a181414141414ff191a9a1e1eff20a01d9d239d22a21c9c219d)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed254 : TailBand 123480 123816 18 4 :=
  subband large29 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large30 : ∀ x : ℝ, TailArc 123748 124018 17 3 x :=
  all_of_tape (fuel:=15) (tape:=Sweep.bytes 272 0x1e1e1a1414141412ff191a1aff1b1a1a14141214141814941414141414ff1719ff1e1e1e1c1a1a1414141414ff1014141414149419ff1e1e1e1e1a1a14141414141414141414ff12921214141414ff191a1a1414141414ff12141414141414141414ff139318ff1819971e12141414141814941414141414ff17191a1a1a9a1e1e1e1a1a1a141214141416961414141414ff1519ff1b1e1a14141414141414141414ff12921414141412ff191a1a1414141414ff14141414121414141414ff1393181aff1819971e1e1e1e1a1414141414ff151414141414ff181aff1e1e1e1e1a141414141216961414141414ff15191a1aff1a1a181414141414ff191a9a1e1eff20a01d9d1c239d221d9d1c9c219d)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed261 : TailBand 123748 124018 18 4 :=
  subband large30 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large31 : ∀ x : ℝ, TailArc 123994 124257 17 3 x :=
  all_of_tape (fuel:=17) (tape:=Sweep.bytes 314 0x1e1e1a1414141412ff191a1aff1b1a1a14141214141814941414141414ff1719ff1e1e1e1c1a1a1414141414ff1014141414149419ff1e1e1e1e1a1a14141414141414141414ff12921214141414ff191a1a1414141414ff12141414141414141414ff139318ff1819971e1e1e1e1a1a1414141414ff1414141414ff18ff1e12141414141814941414141414ff17191a1a1a9a1e1e1e1a1a1a141214141416961414141414ff1519ff1b1c1a1414141414ff1414141410ff191aff1e1e1e1e1a14141414141414141414ff12921414141412ff191a1a1414141414ff14141414121414141414ff1393181aff1819971e1e1e1e1a1414141414ff151414141414ff1a1aff1e1e1e1e1a141414141216961414141414ff15191a1aff1a1a181414141414ff191a9a1e1eff20a01d9d1c9c239d22a21d9d1c9c219d)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed268 : TailBand 123994 124257 18 4 :=
  subband large31 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large32 : ∀ x : ℝ, TailArc 124250 124500 17 3 x :=
  all_of_tape (fuel:=17) (tape:=Sweep.bytes 314 0x1e1e1a1414141412ff191a1aff1b1a1a14141214141814941414141414ff1719ff1e1e1e1c1a1a1414141414ff1214141414149419ff1e1e1e1e1a1a14141414141414141414ff12921214141414ff191a1a1414141414ff14141414141414141414ff139318ff1819971e1e1e1e1a1a1414141414ff1414141414ff18ff1e12141414141814941414141414ff17191a1a1a9a1e1e1e1a1a1a141214141416961414141414ff1519ff1b1c1a1414141414ff1414141412ff191aff1e1e1e1e1a14141414141414141414ff12921414141412ff191a1a1414141414ff14141414141414141414ff1393181aff1819971e1e1e1e1a1414141414ff151414141414ff1a1aff1e1e1e1e1a141414141216961414141414ff15191a1aff1a1a181414141414ff191a9a1e1eff20a01d9d1c9c239d22a21d9d1c9c219d)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed274 : TailBand 124250 124500 18 4 :=
  subband large32 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large33 : ∀ x : ℝ, TailArc 124500 124750 17 3 x :=
  all_of_tape (fuel:=17) (tape:=Sweep.bytes 324 0x1e1e1a1414141412ff191a1aff1b1a1a14141214141814941414141414ff1719ff1e1e1e1c1a1a1414141414ff1214141414149419ff1e1e1e1e1a1a141414141412921214141414ff191a1a1414141414ff1214141414ff191a1a1414141414ff1414141414ff1318ff189819971e1e1e1e1a1a1414141414ff151414141414ff18ff1e12141414141814941414141414ff17191a1a1a9a1e1e1e1a1a1a141214141416961414141414ff1519ff1b1c1a1414141414ff14141414121494191aff1e1e1e1e1a141414141412921414141412ff191a1a1414141414ff1414141412ff191a1a1414141414ff1414141414ff13181aff189819971e1e1e1e1a1414141414ff151414141414ff1a1aff1e1e1e1e1a141414141216961414141414ff15191a1aff1a1a181414141414ff191a9a1e1eff20a01d9d1c9c239d22a21d9d1c9c219d)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed279 : TailBand 124500 124750 18 4 :=
  subband large33 (by decide) (by decide) (by decide) (by decide)

end HeptagonalAnnulus.JoinedSeeds

namespace HeptagonalAnnulus.JoinedSeeds


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large34 : ∀ x : ℝ, TailArc 124750 125000 17 3 x :=
  all_of_tape (fuel:=17) (tape:=Sweep.bytes 324 0x1e1e1a1414141414ff191a1aff1b1a1a14141214141814941414141414ff1719ff1e1e1e1c1a1a1414141414ff121214141414149419ff1e1e1e1e1a1a1414141414ff1214141414ff191a1a1414141414ff1214141414ff191a1a1414141414ff1414141414ff18ff189819971e1e1e1e1a1a1414141414ff15141414141413931aff1e12141414141814941414141414ff17191a1a1a9a1e1e1e1a1a1a141414141416961414141414ff1519ff1b1c1a1414141414ff1214141414121494191aff1e1e1e1e1a1414141414ff1414141412ff191a1a1414141414ff1414141412ff191a1a1414141414ff1414141414ff181aff189819971e1e1e1e1a1414141414ff15141414141413931a1aff1e1e1e1e1a141414141216961414141414ff15191a1aff1a1a181414141414ff191a9a1e1eff20a01d9d1c9c239d22a21d9d1c9c219d)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed284 : TailBand 124750 125000 18 4 :=
  subband large34 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large35 : ∀ x : ℝ, TailArc 128295 129119 11 6 x :=
  all_of_tape (fuel:=3) (tape:=Sweep.bytes 177 0x1616141514ff171614131514ff1614121514ff16ff1616141514ff16121415141714941614131514ff1614100c0706060508ff0a0c09ff100e101292151514ff16141512161696ff1616141514ff1612141514ff161413101514ff1614151514ff1614151416ffff1616141514ff171612101010080c0c0804080706ff0cff101494131514ff1614121514ff1614151514ff15141614151416ffff171612131514ff1614121514ff161614151416ffffff)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed290 : TailBand 128295 129119 17 6 :=
  subband large35 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large36 : ∀ x : ℝ, TailArc 129119 129531 11 6 x :=
  all_of_tape (fuel:=5) (tape:=Sweep.bytes 256 0x16161415141616141514ff1393171614131514ff1614121514ff16141512161696ff1616141514ff161214151417931614131514ff1614100c07060605080706060508ff04840a0c09ff100e1012921514ff1614151216ffff1616141514ff1612101010080c0c0605080706ff0cff1014941514ff161413151416141315141614101514ff129213931614100c0706060508ff0a0c09ff100e10ff151514ff1614151416ffff1616141514ff1612101010080c0c08050807060804080706ff05850cff10ff131514ff1614121514ff1614151514ff161614151416ffff1616141514ff171614131514ff1614121514ff1616141514161614151416ff1292ffff)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed297 : TailBand 129119 129531 17 6 :=
  subband large36 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large37 : ∀ x : ℝ, TailArc 151060 151389 15 4 x :=
  all_of_tape (fuel:=9) (tape:=Sweep.bytes 109 0x1e1e1e1e1e1e1e1e1e1e1e1e141010101010ff151616ff1a1a1a161616121010101010ff151292141315161616961a1a1a1616161215ff170e10101010149413151616ff131a1a1a1616141010101010ff15ffff169617971e1e1e1e1c1e1e1e1e1c1e1eff1c9c1f9d1e9e1d9d)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed298 : TailBand 151060 151389 18 4 :=
  subband large37 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large38 : ∀ x : ℝ, TailArc 158690 159056 15 4 x :=
  all_of_tape (fuel:=9) (tape:=Sweep.bytes 73 0x1e1e1e1e1e1e1e1e1e1e1e1e0e101010101410901010101010ff151616ff1a1a1a1616161010101010ff1010101010ff1115ffff1e1e1e1e1e1e1e1e1e1e1e1eff1c9c1f9d1e9e1d9d)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed367 : TailBand 158690 159056 18 4 :=
  subband large38 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large39 : ∀ x : ℝ, TailArc 198240 198728 13 5 x :=
  all_of_tape (fuel:=3) (tape:=Sweep.bytes 88 0x1a1a1a1a1a1a1a1a1a1aff18981a1a1a1a1aff1b1a1a0a0c0c0c0c100c8c0c0c0c0c0cff111212ff1616161212120c0c0c0c0cff0c0c0c0c0cff0d11ffff1a1a1b991a1a1a181a1a1a9a1a1a181a1a1a1a1a1a1aff1999ff)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed380 : TailBand 198240 198728 18 5 :=
  subband large39 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large40 : ∀ x : ℝ, TailArc 200682 201505 13 5 x :=
  all_of_tape (fuel:=5) (tape:=Sweep.bytes 96 0x1a1a1a1a1a1a1a1a1a1aff18981a1a1a1a1aff1a1a1a1a1a1a1a0a0e0c0d0c0c8c0c0d0c0e0eff101212ff1616161212120e0c0d0c0eff0d0c0e0c0dff0dffff1a1a1a1a161a1aff1b991a9a1a1a181a1aff1a1a1a1a1a1a1a1a1a1aff1999ff)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed381 : TailBand 200682 201231 18 5 :=
  subband large40 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed382 : TailBand 201231 201505 18 5 :=
  subband large40 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large41 : ∀ x : ℝ, TailArc 209332 209797 14 5 x :=
  all_of_tape (fuel:=5) (tape:=Sweep.bytes 217 0x1c1c1a1b1a1c1c1a1b1aff19991d1c1a191b1a1c1a191b1aff18981c1a16120d0c0c0b0e0d0c0c0b0eff0a8a10120fff16141618981b1aff1c1a1b181c1c9c1c1c1a1b1aff1c181616160c12120c0b0e0d0cff120e12120c0b0e0d0cff120e8e118f16ff1b1aff1c1a191b1aff1c1a16120d0c0c0b0eff10120f120d0c0c0b0eff10120fff10900f161416ff1b1cff1c1a1b1a1cff1c1c1a1b1aff1d1c1a1616160e12120c0b0e0d0c0c0a0e0d0cff0b8b12ff16ff191b1aff1c1a191b1a1c1a181b1aff19991c1c1a1b1a1c1c1a1b1a1cff1898ff1d9d1c9c)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed384 : TailBand 209332 209797 18 5 :=
  subband large41 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large42 : ∀ x : ℝ, TailArc 318112 318662 16 4 x :=
  all_of_tape (fuel:=9) (tape:=Sweep.bytes 73 0x20202020202020202020202010121212121612921212121212ff171818ff1c1c1c1818181212121212ff1212121212ff1317ffff202020202020202020202020ff1e9e219f20a01f9f)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed385 : TailBand 318112 318662 19 4 :=
  subband large42 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large43 : ∀ x : ℝ, TailArc 397456 398189 14 5 x :=
  all_of_tape (fuel:=3) (tape:=Sweep.bytes 88 0x1c1c1c1c1c1c1c1c1c1cff1a9a1c1c1c1c1cff1d1c1c0c0e0e0e0e120e8e0e0e0e0e0eff131414ff1818181414140e0e0e0e0eff0e0e0e0e0eff0f13ffff1c1c1d9b1c1c1c1a1c1c1c9c1c1c1c1c1c1c1c1c1c1cff1b9bff)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed386 : TailBand 397456 398189 19 5 :=
  subband large43 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large44 : ∀ x : ℝ, TailArc 416570 417966 15 6 x :=
  all_of_tape (fuel:=5) (tape:=Sweep.bytes 153 0x1e1e1c1d1c1e1e1c1d1cff1b9b1f1e1c18181808040a0a0aff100f0e10ff14140e0d100f0eff141014140e0d100f0e0e0c100f0eff0d8d14ff139318ff1b1d1c1f9b1e1c1b1d1c1e1c1b1d1c1e1c1a1d1cff1a9a1b9b1e1c18140f0e0e0d100f0e0e0d10ff0c8c121411140f0e0e0d10ff1214100f0c0e0a0a0a050affffff12921816181a9a1d1eff1e1e1c1d1c1e1e1c1d1c1e1e9e1a9aff)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed387 : TailBand 416570 417268 19 6 :=
  subband large44 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed388 : TailBand 417268 417966 19 6 :=
  subband large44 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large45 : ∀ x : ℝ, TailArc 500000 500485 19 3 x :=
  all_of_tape (fuel:=25) (tape:=Sweep.bytes 474 0x22221e1818181818ff1d1e1eff1f1e1e1818161818189818181818181818181818ff15951b1dff222222201e1e1818181818ff181dff222222201e1e1818181818ff16161818181818981dff222222221e1e1818181818ff16181818181618181818ff15951d1e1e18181818181818181818ff159516181818181618181818ff14941d1e1e18181818181818181818ff14941818181818ff1cff1c9c1d9b222222221e1e1818181818ff19181818181817951eff222222221e1e191818181818ff1eff2216181818181c189818181818181818181818ff15951b1d1e1e1e9e2222221e1e1e181618181818181818181a9a14941818181818ff191dff1f201e1818181818ff181d1eff222222201e1818181818ff16181818181618981d1eff222222221e1818181818ff18181818161818181816ff15951d1e1e18181818181818181818ff159518181818161818181816ff14941d1e1e18181818181818181818ff14941818181818ff1c1eff1c9c1d9b222222221e1818181818ff19181818181817951e1eff222222221e191818181818ff1e1eff222222221e181818181618181818161a9a14941818181818ff191e1eff1e1e1c1818181818ff1d1e9e2222ff24a41e9e219f20a01f9f279f26a61e9e219f20a01f9f259f)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed389 : TailBand 500000 500485 19 3 :=
  subband large45 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large46 : ∀ x : ℝ, TailArc 654417 662870 18 7 x :=
  all_of_tape (fuel:=9) (tape:=Sweep.bytes 377 0x2424222322241214101010100c080705060808ff0c0cffff1615ff181a1516141416ff1aff1e1a1a101010090a0c0c0506080807ffff10ff16151416ff1a1414161516ffff1e1eff1e1e1e0e0705060806ff090a0c0cff101010ff16151416ff1a1a1413161514ff1aff1eff232224221e1e1e100705060808ff090a0c0cff101010ff16151416ff161a1a141312161514ff1aff1e1e1a1512140c0c0c080807050608ffff10101010ff16ff181a1615161414ffff1e1516141416ff1a1a16101010100807050608ff090a0c0cffff161514ff1aff1e1e1a151414131216ff181a161512141010100c0c0c080808070506ffff10ff1795ff1e1c1eff219f20a0232424221e1a1514141216ff181a161512141010100c0c0c080808070506ffff10ffffff1e1c1eff1e1e1414161516ff1a16151214100608080705ff0c0c0c08ff101010ffff181aff1e1a1615161414ff1a1a14160c0c0808070506ff090aff10101010ff1615ffffff242422232224ff25a322a223a324a4)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed390 : TailBand 654417 657798 20 7 :=
  subband large46 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed391 : TailBand 657798 661180 20 7 :=
  subband large46 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed392 : TailBand 661180 662870 20 7 :=
  subband large46 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large47 : ∀ x : ℝ, TailArc 662870 664561 18 7 x :=
  all_of_tape (fuel:=13) (tape:=Sweep.bytes 268 0x242422232224241e1e1e1216151414ff1a1a1413161514ff1aff1e221c9c232224221e1e1e0e0704060808ff090a0c0cff101010ff16151416ff1a1a1413161514ff1a0e0704060808ff090a0c0c0a8a101010ff16151416ff1a1a1413161514ff1a161a1a14131615141412161514ff13931aff199716961eff212322242221232224221e1a15141413161514141316ff1292181a171a1514141316ff181a161512141010100c0c0c080808070406ffff0b10ffff1a1514141316ff181a161512141010100c0c0c080808070406ffff10ffffff179718981e1c1e20a0232424221e1a1514141216ff1a1a1615141413ffff1e1e1eff1d2322242422232224ff21a125a120a021a124a420a0)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed393 : TailBand 662870 664561 20 7 :=
  subband large47 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large48 : ∀ x : ℝ, TailArc 796378 797477 15 5 x :=
  all_of_tape (fuel:=3) (tape:=Sweep.bytes 88 0x1e1e1e1e1e1e1e1e1e1eff1c9c1e1e1e1e1eff1f1e1e0e101010101410901010101010ff151616ff1a1a1a1616161010101010ff1010101010ff1115ffff1e1e1f9d1e1e1e1c1e1e1e9e1e1e1e1e1e1e1e1e1e1eff1d9dff)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed394 : TailBand 796378 797477 20 5 :=
  subband large48 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large49 : ∀ x : ℝ, TailArc 3238275 3242501 17 8 x :=
  all_of_tape (fuel:=5) (tape:=Sweep.bytes 126 0x22222222222222222222ff20a02222222222ff22222222222222121614151010100607080506ff0c0c060cff101494ff1415141616ff181a1aff1e1e1e1a1a1a1614151416ff100c090c0a0805060607ffff10100eff1514161415ffffff222222221e2222ff23a122a22222202222ff22222222222222222222ff21a1ff)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed396 : TailBand 3238275 3242501 22 8 :=
  subband large49 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large50 : ∀ x : ℝ, TailArc 3322805 3349312 18 8 x :=
  all_of_tape (fuel:=3) (tape:=Sweep.bytes 198 0x2424222322ff2524221e1e1e0e0704060808ff090a0c0c0704060808ff090a0c0cff0a8a101010ff16151416ff1a1a1413161514ff1a100704060808ff090a0c0cff101010ff16151416ff161a1a1412161514ff1aff19991eff21232225a3242221202322ff24221e1a1514141316ff181a161512141010100c0c0c080808070406ffff10ff17951a1514141316ff181a161512141010100c0c0c080808070406ff0c0c0c080808070406ffff0b8b10ffffff18981e1c1e20a02324ff24242223222424a4ff)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed397 : TailBand 3322805 3332560 22 8 :=
  subband large50 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed398 : TailBand 3343728 3349312 22 8 :=
  subband large50 (by decide) (by decide) (by decide) (by decide)

end HeptagonalAnnulus.JoinedSeeds

namespace HeptagonalAnnulus.JoinedSeeds


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large51 : ∀ x : ℝ, TailArc 3521802 3541608 22 8 x :=
  all_of_tape (fuel:=7) (tape:=Sweep.bytes 440 0x22100c0c0608080705ff090cff101010ff16151416ff1a1a1416131615ff1a100c0c0608080705ff08080807040609870cff101010ff16151416ff1a1a1416131615ff1aff19991e1e1e1eff20232224ff2828262224241e1615141613ff1a1a171aff1e1e1eff232224241e1615141613ff161a1a1612161514ff1aff1e1e1eff23ff22a2221e1e1e1a1514161216ff181a100705060808ff08040608080709870c0c0cff101010ff16151614ff1a1514161216ff181a10080406080807ff0c0c0cff101010ff16151614ffff18981e219d232424ff242828282424221e161514161010100c0c0c0608080705ff09ff10ffff1a1a1613161514ff1a161514161010100c0c0c0608080705ff0808080704060987ff10ffff1a1a1613161514ff1aff19991e1e1eff202325a3221e1e1e1a1514161316ff1a1a12161514161795ff1eff232424221e1e1e1a161a1a1216151416ffff1eff222424ff23a32828282424221e1e1e1e1a1416121615ff181a161516141010100c0705060808ff08040608080709870c0cff10ffff1a1416121615ff181a161516141010100c080406080807ff0c0cff10ffffff1898219d23ff2ca726a627a72c)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed399 : TailBand 3521802 3528404 22 8 :=
  subband large51 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed400 : TailBand 3528404 3541608 22 8 :=
  subband large51 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large52 : ∀ x : ℝ, TailArc 3541608 3568016 22 8 x :=
  all_of_tape (fuel:=7) (tape:=Sweep.bytes 420 0x22100c0c0608080705ff090cff101010ff16151416ff1a1a1416131615ff1a100c0c0608080705ff08090cff101010ff16151416ff1a1a1416131615ff1aff19991e1e1e1eff20232224ff2828262224241e1615141613ff161a1a161216151417951aff1e1e1eff2322a2221e1e1e1a1514161216ff181a1008040608080709870c0c0cff101010ff16151614ff1a1514161216ff1a1a10080406080807ff0c0c0cff101010ff16151614ffff18981e20219f232424221e1e1e1a1514161316ff1a1a17ff1eff232424ff24a42828282224241e161a1a1612161514ff1aff1e1e1eff232424221e161514161010100c0c0c0608080705ff09ff10ffff1a1a1613161514ff1a161514161010100c0c0c0608080705ff0809ff10ffff1a1a1613161514ff1aff19991e1e1eff202123ff25a3221e1e1e1a1514161316ff141a1a12161514161795ff1eff232424ff232828282424221e1e1e1e1a1416121615ff181a161516141010100c08040608080709870c0cff10ffff1a1416121615ff1a1a161516141010100c080406080807ff0c0cff10ffffff1898219f23ff2ca726a627a72c)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed401 : TailBand 3541608 3554812 22 8 :=
  subband large52 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed402 : TailBand 3554812 3568016 22 8 :=
  subband large52 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large53 : ∀ x : ℝ, TailArc 3568016 3581220 22 8 x :=
  all_of_tape (fuel:=7) (tape:=Sweep.bytes 418 0x22100c0c0608080705ff090cff101010ff16151416ff1a1a1416131615ff1a100c0c08090cff101010ff16151416ff1a1a1416131615ff1aff19991e1e1e1eff2322242220232424ff20a02828262224241e1615141613ff161a1a161216151417931aff1e1e1eff23ff222021232424221e1e1e1a1514161216ff181a1008090c0c0cff101010ff16151614ff1a1514161216ff1a1a10080406080807ff0c0c0cff101010ff16151614ffff18981eff232424221e1e1e1a1514161316ff1a1a17ff1eff232424ff21a124a42828282224241e161a1a1612161514ff1aff1e1e1eff232224221e161514161010100c0c0c0608080705ff09ff10ffff1a1a1613161514ff1a161514161010100c0c0c0809ff10ffff1a1a1613161514ff1aff19991e1e1eff23242422202123ff25a120a0221e1e1e1a1514161316ff161a1a12161514161793ff1eff232424ff28282824242221232424221e1e1e1e1a1416121615ff181a161516141010100c08090c0cff10ffff1a1416121615ff1a1a161516141010100c080406080807ff0c0cff10ffffff1898ff23ff21a12ca726a627a72c)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed403 : TailBand 3568016 3581220 22 8 :=
  subband large53 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large54 : ∀ x : ℝ, TailArc 22369646 22406436 20 9 x :=
  all_of_tape (fuel:=5) (tape:=Sweep.bytes 656 0x282828262828281e0c080804050804840c0c0cff12111012ff161610120f1211ff160c0808040508ff0c0c0cff12111012ff161610120f1211ff16ff15931a1a1a1aff1f1e201e1a1f1e20ff1c9c2424221e20201a121110120fff16161316121110120fff1616120e121110ff16101616120e121110ff16ff139312921a1a1aff1fffff2628ff29a528281e1c1f1e20ff2424221e20201a121616120e121110ff16ff1a1a1aff1fff1e1c1f2020ff2424241e20201a121616120e121110ff16ff1a1a1aff1fff21ff22a2282828281e1c1f2020ff24242421ff282828281e1d1f2020ff24242421ff2828ff26a625a528281e1d1f2020ff242424211e1d1f20201e1a1a1a161110120e12ff14160c0405080808ff0c0c0cff12111210ff161110120e12ff14160c0405080808ff050c0c0cff12111210ffff14941aff1f2020ff1d9d2424241e201e1a121110120c0c0c080808040504840cffff1616120f121110ff16121110120c0c0c0808080405ff0cffff1616120f121110ff16ff15931a1a1aff1f1e201e1c1fff1c9c2024242420201e1c1fffff21a120a02828ff28282024242420201e1c1fffff282828282024242420201e1c1fffff282828281e1a1a1a161110120f12ff161613ff1aff1f202020a024242420201e1d1fff1e1a1a1a161110120f12ff161613ff1aff1f2020ff24242420201e1d1fffff23a12828ff24a427a528281e1a1a1a161110120f12ff161613161110120f12ff16160e12111012ff161216160e12111012ffff139312921aff1f2020ff24242420201e1d1f20201e1a1a1a1a1610120e1211ff1416121112100c0c0c0804050808ff0cffff1610120e1211ff1416121112100c0c0c0804050808ff050cffffff1494ff1fff1d9dff28282828262828ff28a8ff)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed404 : TailBand 22369646 22406436 25 9 :=
  subband large54 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large55 : ∀ x : ℝ, TailArc 71624400 71763617 24 8 x :=
  all_of_tape (fuel:=9) (tape:=Sweep.bytes 513 0x3030302e303030261410100a0d10ff141414ff1a19181aff1e1e181a171a19ff1e1410100c0d10ff141414ff1a19181aff1e1e181a171a19ff1eff1d9b22222222ff2726282624272628ff24a42c2c2a262828221a19181a17ff1e1e1b1e1a19181a17ff1e1e1a161a1918ff1e1a1e1e1a161a1918ff1eff1b9b1a9a222222ff27ff2624272828ff2c2c2c262828221a1e1e1a161a1918ff1eff222222ff27ff29ff2aaa303030302625272828ff2c2c2c292625272828262222221e19181a161aff1c1e140c0d101010ff141414ff1a191a18ff1e19181a161aff1c1e140c0d101010ff141414ff1a191a18ffff1c9c22ff272828ff25a52c2c2c262826221a19181a1414141010100a0dff14ffff1e1e1a171a1918ff1e1a19181a1414141010100c0dff14ffff1e1e1a171a1918ff1eff1d9b222222ff272628262427ff24a4282c2c2c2828262427ffff29a928a830303030262222221e19181a171aff1e1e1bff22ff27282828a82c2c2c2828262527ff262222221e19181a171aff1e1e1b1e19181a171aff1e1e161a19181aff1e1a1e1e161a19181affff1b9b1a9a22ff272828ff2c2c2c2828262527282826222222221e181a161a19ff1c1e1a191a18141414100c0d1010ff14ffff1e181a161a19ff1c1e1a191a18141414100c0d1010ff14ffffff1c9cff27ff25a5ff2ba9303030302e3030ff31af2eae2faf30b0)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed405 : TailBand 71624400 71763617 27 8 :=
  subband large55 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large56 : ∀ x : ℝ, TailArc 73712657 73851875 24 10 x :=
  all_of_tape (fuel:=9) (tape:=Sweep.bytes 303 0x3030302e3030302624272828ff2c2c2c262828221a1e1e1b1e1a19181a171a9a171e1e1a141414121416961a1918ff1eff1b9b222222ff27ffff3030303026202222222224a425272828ff2c2c2c262828221a19181a1414141010100a0c0c0b0606060606ffff0c0c0606060606ff0b080c0888ff14ffff1e1e1a1414141214ff1a1918ff1eff222222ff27ff29262c2c2c29262222221e19181a1214141414ff1aff1e1e140b0906060606040a8a0c0cff090606060606ff0a0c0c0bff101010ff141414ff1a191a1affff22ff27282828a82c2c2c282826222022222224a42527ffff28a829a930303030262222221e19181a1414141414ff171aff1e1e161a191a1a16961b1e1a1e1e1bff1a9a22ff272828ff2c2c2c2828262527ffff303030302e3030ff31af2eae2faf30b0)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed406 : TailBand 73712657 73851875 27 10 :=
  subband large56 (by decide) (by decide) (by decide) (by decide)

end HeptagonalAnnulus.JoinedSeeds

namespace HeptagonalAnnulus.JoinedSeeds


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large57 : ∀ x : ℝ, TailArc 112032180 112697664 27 10 x :=
  all_of_tape (fuel:=7) (tape:=Sweep.bytes 706 0x2c1a1616101212110fff1316ff1a1a1aff201f1e20ff24241e201d201fff241a1616101212110fff121212110e10139116ff1a1a1aff201f1e20ff24241e201a161212110e10ff10110c0c0804080508ff0c0cff1212ff161614941a1a1a1d99201fff24ff23a328282828ff2a2d2c2eff3232302c2e2e28201f1e201dff24241e1a1a1a101212110c0805080804ff0c0c0cffff1212110f10ff161616ff1aff201f1e219f24ff282828ff2d2c2e2e28201f1e201a1a1a161616101212110eff1210110408050808ff0c0c0c0cff12ff14941a1d99ff202424201c201f1eff24ff282828ff2dff2cac2f2c282828241f1e201612110c0c0c0508080408ff0cff1012ff110f101212ff1616ff151a1a1a1aff1c20ff22241a110f101212ff120e101212111391161616ff1a1a1aff201f201eff241f1e201c20ff22241a120e10121211ff161616ff1a1a1aff201f201effff22a2282ba72d2e2eff2e3232322e2e2c28201f1e201a1a1a161616101212110fff13ff1affff2424201d201f1eff24201f1e201a1a1a161616101212110fff121212110e101391ff1affff2424201a1a1a1a16161212110e10ff10110c0805080804ff0c0c0cff1212ff1614941d99201f1eff24ff23a3282828ff2a2d2fad2c282828241f1e201d20ff24241a110c0c0c0c0808040805ffff101212ff0f10121211ff161616ff151a1a1aff1a201f1e1e219fff28ff2d2e2e2c282828241f1e201a161616110e101212ff0c0c0c0508080408ff0cff12121011ffff1a1a1aff20ff2024241c201f1e20ffff28ff2c2e2e2eae2dad3232322e2e2c28282828241e201a1a1a161612110c0c0804080508ff0c0cff1012ff110f101212ff16ff151aff1c201fff2224201f201e1a1a1a16110f101212ff120e1012121113911616ff1affff241e201c201fff2224201f201e1a1a1a16120e10121211ff1616ff1affffff22a22ba72dff36b130b031b136)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed407 : TailBand 112032180 112364922 27 10 :=
  subband large57 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed408 : TailBand 112364922 112697664 27 10 :=
  subband large57 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large58 : ∀ x : ℝ, TailArc 408308224 408659424 24 5 x :=
  all_of_tape (fuel:=5) (tape:=Sweep.bytes 116 0x303030303030303030303030303030ff2eae2dad30303030303030303030ff2cac31303020222222222622a22222222222ff272828ff2c2c2c2828282222222222ff2222222222ff2327ffff303031ad3030302e303030302e303030b02dad30302e303030303030303030303030ff2cac2fadff)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed409 : TailBand 408308224 408659424 29 5 :=
  subband large58 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large59 : ∀ x : ℝ, TailArc 817318848 817670049 25 5 x :=
  all_of_tape (fuel:=5) (tape:=Sweep.bytes 190 0x3232323232ff3232323232ff3332322e323232b232323032323232303232ff2eae32323232323232323232ff30b032323232323232323232ff2eae3232282424242424ff292a2a222424242424a42424242424ff292a2aff24a42e2e2e2a2a2a2424242424ff2424242424ff252a2a2a2424242424ff29ff25a5ff3232ff32323032323232303232ff2faf32323232323232323232ff31af32323232323232323232ff2faf3232323232ff33323232303232ff3232323232ffff33b332b2)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed410 : TailBand 817318848 817670049 30 5 :=
  subband large59 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large60 : ∀ x : ℝ, TailArc 817670049 818021250 25 5 x :=
  all_of_tape (fuel:=5) (tape:=Sweep.bytes 190 0x3232323232ff3232323232ff3332322e323232b232323032323232303232ff2eae32323232323232323232ff30b032323232323232323232ff2eae3232282424242424ff292a2a222424242424a42424242424ff292a2aff24a42e2e2e2a2a2a2424242424ff2424242424ff252a2a2a2424242424ff29ff25a5ff3232ff32323032323232303232ff2faf32323232323232323232ff31af32323232323232323232ff2faf3232323232ff33323232303232ff3232323232ffff33b332b2)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed411 : TailBand 817670049 818021250 30 5 :=
  subband large60 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large61 : ∀ x : ℝ, TailArc 916792320 920295780 30 12 x :=
  all_of_tape (fuel:=7) (tape:=Sweep.bytes 534 0x32201c1c16191cff202020ff26252426ff2a2a2426232625ff2a201c1c18191cff202020ff26252426ff2a2a2426232625ff2aff29a92e2e2e2eff3332343230333434ff30b03838363234342e2625242623ff262a2a262226252427a32aff2e2e2eff33ff323031333434322e2e2e2a2524262226ff282a2018191c1c1cff202020ff26252624ff2a2524262226ff2a2a2018191c1c1cff202020ff26252624ffff28a82eff333434322e2e2e2a2524261e20202020ff2326ff2a2a2017121212120e0e0a08090a0406050604ffff0e060a0a0405060504ff090affffff161818ff1212121210ff16181817ff1c1c1cff202020ff26252624ff27ff2eff333434ff31b134b43838383234342e262524262020201c1c1c161818171212121012ffff1816170a05040404060888090a07ff0e0604040605ff0a08090aff0e0eff12121212ff18ffff20ff26a62a2a262020201e2022a2262524ff2aff2e2e2eff333234322e262524262020201c1c1c1619ff20ffff2a2a2623262524ff2a262524262020201c1c1c1819ff20ffff2a2a2623262524ff2aff29a92e2e2eff33343432303133ff35b130b0322e2e2e2a2524262326ff262a2a222625242627a3ff2eff333434ff38383834343231333434322e2e2e2e2a2426222625ff282a262526242020201c18191c1cff20ffff2a2426222625ff2a2a262526242020201c18191c1cff20ffffff28a8ff33ff31b13cb736b637b73c)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed412 : TailBand 916792320 920295780 30 12 :=
  subband large61 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large62 : ∀ x : ℝ, TailArc 1306143750 1307234375 28 4 x :=
  all_of_tape (fuel:=17) (tape:=Sweep.bytes 101 0x38383838383838383838383838383838383838383838282a2a2a2a2e2aaa2a2a2a2a2aff2f3030ff3434343030302a2a2a2a2aff2a2a2a2a2aff2b2fffff38383838363838383836383838383838383838383838ff36b635b534b439b538b835b534b437b5)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed413 : TailBand 1306143750 1307234375 31 4 :=
  subband large62 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large63 : ∀ x : ℝ, TailArc 1840591560 1842816425 31 12 x :=
  all_of_tape (fuel:=11) (tape:=Sweep.bytes 498 0x34221e1e181b1eff222222ff28272628ff2c2c2628252827ff2cff2b30303030ff3534363432353636ff32b23a3a38343636302827262825ff2c2c292c262c2c292c282c2c2824282726ff2cff28a829a930303030282c2c2824282726ff2cff303030ff2cac35ff343233353636ff3a3a3a34363630282726282222221e1e1e181a1a191414141214ffff1a18190c0a0b0c09ff100606060606ff0c0a0b0cff1010ff14141414ff1affff22ff28a82c2c28222222202224a4282726ff2cff303030ff35ff373433353636343030302c2726282428ff2c2c221a1b1e1e1eff222222ff28272826ff2aaa30ff353636ff33b33a3a3a34363430282726282222221e1e1e181bff22ffff2c2c2825282726ff2cff2b303030ff353636343235ff32b2343030302c2726282022222222ff2528ff2c2c22191414141410100c0a0b0c0606060606ffff10080c0c0b0cffffff181a1aff1414141412ff181a1a19ff1e1e1eff222222ff28272826ff29ff30ff35363636b63a3a3a363634323335ff343030302c2726282528ff2c2c29ff303030302c2726282528ff2c2c292c262c2c292c282c2c2428272628ffff28a829a930ff2dad353636ff3a3a3a3636343335363634303030302c2628242827ff2c2c282728262222221e1a1b1e1eff22ffff2aaaff35ff33b33eb738b837b736b639b73e)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed414 : TailBand 1840591560 1842816425 31 12 :=
  subband large63 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large64 : ∀ x : ℝ, TailArc 2614468750 2615559375 29 4 x :=
  all_of_tape (fuel:=17) (tape:=Sweep.bytes 123 0x3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a302c2c2c2c2cff3132322a2c2c2c2c2cac2c2c2c2c2cff313232ff2cac3636363232322c2c2c2c2cff2c2c2c2c2cff2d3232322c2c2c2c2cff31ff2dadff3a3a3a3a383a3a3a3a383a3a3a3a3a3a3a3a3a3a3a3aff38b837b736b63bb73aba37b736b639b7)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed415 : TailBand 2614468750 2615559375 32 4 :=
  subband large64 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large65 : ∀ x : ℝ, TailArc 5231118750 5232209375 30 4 x :=
  all_of_tape (fuel:=33) (tape:=Sweep.bytes 281 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c322e2e2e2e2eff333434ff3838383434342e2c2e2e2eff2e2e2e2e2effffff3c3c3c3c322e2e2e2e2eff3334342c2e2e2e2e2c2e2e2e2e2eae29a92e2e2e2e2e2e2e2e2e2e2e2e2e2e2eff29a928a8333434ff2eae3838383434342e2e2e2e2e2e2e2e2e2e2e2e2e2e2eff29a928a82e2e2e2e2e2e2e2e2e2eff28a82f3434342e2e2e2e2eff33ff2fafff3c3c3c3c2c2e2e2e2eff2e2e2e2e2eff333434ff3838383434342e2e2e2e2eff33ffff3c3c3c3c3a3c3c3c3c3a3c3c3c3c3a3c3c3c3c3a3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cff37b73aba39b736b637b738b83db736b637b73cbc39b736b637b738b83bb736b6)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed416 : TailBand 5231118750 5232209375 33 4 :=
  subband large65 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large66 : ∀ x : ℝ, TailArc 5232209375 5233300000 30 4 x :=
  all_of_tape (fuel:=33) (tape:=Sweep.bytes 281 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c322e2e2e2e2eff333434ff3838383434342e2c2e2e2eff2e2e2e2e2effffff3c3c3c3c322e2e2e2e2eff3334342c2e2e2e2e2c2e2e2e2e2eae29a92e2e2e2e2e2e2e2e2e2e2e2e2e2e2eff29a928a8333434ff2eae3838383434342e2e2e2e2e2e2e2e2e2e2e2e2e2e2eff29a928a82e2e2e2e2e2e2e2e2e2eff28a82f3434342e2e2e2e2eff33ff2fafff3c3c3c3c2c2e2e2e2eff2e2e2e2e2eff333434ff3838383434342e2e2e2e2eff33ffff3c3c3c3c3a3c3c3c3c3a3c3c3c3c3a3c3c3c3c3a3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cff37b73aba39b736b637b738b83db736b637b73cbc39b736b637b738b83bb736b6)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed417 : TailBand 5232209375 5233300000 33 4 :=
  subband large66 (by decide) (by decide) (by decide) (by decide)

end HeptagonalAnnulus.JoinedSeeds

namespace HeptagonalAnnulus.JoinedSeeds


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large67 : ∀ x : ℝ, TailArc 54997024768 55028156250 32 5 x :=
  all_of_tape (fuel:=9) (tape:=Sweep.bytes 391 0x40403e3f3eff41403e3d3f3e403e3d3f3eff3bbb403e3c3f3eff403e3f3c4040c040403e3f3e40403e3f3eff3dbb41403e3d3f3e403e3d3f3eff3cbc403e3a363130302f323130302f32ff2dad343633ff3a383a3cbc3f3e403e3a363130302f322eae343633ff3a383aff3f3eff3bbb403e3f3c40403e3f3c40ff3aba40403e3f3e40403e3f3eff3aba403c3a3a3a303636302f323130ff36323636302f323130ff36ff35b13a3a3a3a323636302f323130ff36ff3aff36b63f3eff403e3d3f3eff403e3a363130302f32ff343633ff3a383a3a363130302f32ff343633363130302f32ff343633ff34b43a383aff37b73f40ff403e3f3e40403e3f3e40ff3bbb40403e3f3e40403e3f3eff3bbb403c3a3a3a323636302f323130ff2f36ff3aff3f3e403e3a3a3a323636302e323130302e323130ff2cac36ff3aff3d3f3eff3aba403e3d3f3e403e3c3f3eff3dbb40403e3f3e40403e3f3e40ff3cbc40403e3f3eff41403e3d3f3eff403e3c3f3e403e3c3f3eff3aba40403e3f3e40ffff3ebe41bf40c03fbf)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed418 : TailBand 54997024768 55028156250 36 5 :=
  subband large67 (by decide) (by decide) (by decide) (by decide)

end HeptagonalAnnulus.JoinedSeeds

namespace PracticalComplements

/-- The subset-sum definition of Nat.IsPractical, written with Mathlib Finsets. -/
def practical (n : ℕ) : Prop :=
  ∀ m, m ≤ n → ∃ s : Finset ℕ, s ⊆ n.divisors ∧ m = ∑ i ∈ s, i

def qualifies (n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ s : ℕ, n ≤ 2*s → s < n → practical s → practical (n-s)

def known : List ℕ := [2,3,4,5,6,8,10,12,14,16,18,20,24,36,48,60,72,84,96,120]

end PracticalComplements

/-! Subset sums and the practical component, adapted from the proof in
the contributor's reduction of Coleman's A017666 (open-math-agents PR 5541).
The prime-power argument is the Stewart–Sierpiński characterization. -/

namespace PracticalComplements
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def subsetSums (A : Set ℕ) : Set ℕ :=
  {m | ∃ s : Finset ℕ, (s : Set ℕ) ⊆ A ∧ m = ∑ i ∈ s, i}

def positivePractical (n : ℕ) : Prop := 0 < n ∧ practical n

theorem practical_one : practical 1 := by
  intro m hm
  interval_cases m
  · exact ⟨∅, by simp, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩


lemma covered_digit_split {m a b p : ℕ} (hp : 0 < p) (hg : p ≤ a + 1)
    (hm : m ≤ a + p * b) : ∃ x ≤ a, ∃ y ≤ b, m = x + p * y := by
  by_cases h : m / p ≤ b
  · have hr := Nat.mod_lt m hp
    have he := Nat.div_add_mod m p
    exact ⟨m % p, by omega, m / p, h, by omega⟩
  · have hle := Nat.mul_le_mul_left p (show b ≤ m / p by omega)
    have he := Nat.mul_div_le m p
    exact ⟨m - p * b, by omega, b, le_rfl, by omega⟩

lemma covered_union_image (A B : Finset ℕ) {p : ℕ} (hp : 0 < p)
    (hd : Disjoint A (B.image (p * ·))) (hg : p ≤ (∑ a ∈ A, a) + 1)
    (hA : ∀ x, x ≤ ∑ a ∈ A, a → x ∈ subsetSums (A : Set ℕ))
    (hB : ∀ x, x ≤ ∑ b ∈ B, b → x ∈ subsetSums (B : Set ℕ)) :
    ∀ m, m ≤ ∑ d ∈ A ∪ (B.image (p * ·)), d →
      m ∈ subsetSums ((A ∪ (B.image (p * ·)) : Finset ℕ) : Set ℕ) := by
  have hsum (s : Finset ℕ) : (∑ d ∈ s.image (p * ·), d) = p * ∑ i ∈ s, i := by
    rw [Finset.sum_image, Finset.mul_sum]
    intro u hu v hv he
    exact Nat.mul_left_cancel hp he
  intro m hm
  rw [Finset.sum_union hd, hsum] at hm
  obtain ⟨x, hx, y, hy, he⟩ := covered_digit_split hp hg hm
  obtain ⟨s, hs, es⟩ := hA x hx
  obtain ⟨t, ht, et⟩ := hB y hy
  have hs' : s ⊆ A := hs
  have ht' : t.image (p * ·) ⊆ B.image (p * ·) := Finset.image_subset_image ht
  refine ⟨s ∪ t.image (p * ·), ?_, ?_⟩
  · exact Finset.union_subset_union hs' ht'
  · rw [Finset.sum_union (hd.mono hs' ht'), hsum, ← es, ← et]
    exact he

lemma practical_prime_layer {c p : ℕ} (hc : 0 < c) (hp : p.Prime) (e : ℕ) :
    (c * p ^ (e + 1)).divisors =
      c.divisors ∪ ((c * p ^ e).divisors.image (p * ·)) := by
  have hn : c * p ^ (e + 1) ≠ 0 := Nat.mul_ne_zero hc.ne' (pow_ne_zero _ hp.ne_zero)
  have hn' : c * p ^ e ≠ 0 := Nat.mul_ne_zero hc.ne' (pow_ne_zero _ hp.ne_zero)
  have he : c * p ^ (e + 1) = p * (c * p ^ e) := by rw [pow_succ]; ac_rfl
  ext d
  simp only [Finset.mem_union, Nat.mem_divisors, hn, hn', hc.ne', ne_eq,
    not_false_eq_true, and_true, Finset.mem_image]
  constructor
  · intro h
    by_cases hpd : p ∣ d
    · obtain ⟨u, rfl⟩ := hpd
      rw [he] at h
      exact Or.inr ⟨u, Nat.dvd_of_mul_dvd_mul_left hp.pos h, rfl⟩
    · exact Or.inl (((hp.coprime_iff_not_dvd.mpr hpd).symm.pow_right _).dvd_of_dvd_mul_right h)
  · rintro (h | ⟨u, hu, rfl⟩)
    · exact dvd_mul_of_dvd_left h _
    · rw [he]
      exact Nat.mul_dvd_mul_left p hu

lemma cover_mul_prime_pow {c p : ℕ} (hc : 0 < c) (hp : p.Prime) (hcp : c.Coprime p)
    (hgap : p ≤ (∑ d ∈ c.divisors, d) + 1)
    (hcover : ∀ m, m ≤ ∑ d ∈ c.divisors, d → m ∈ subsetSums (c.divisors : Set ℕ))
    (e : ℕ) : ∀ m, m ≤ ∑ d ∈ (c * p ^ e).divisors, d →
      m ∈ subsetSums ((c * p ^ e).divisors : Set ℕ) := by
  induction e with
  | zero => simpa using hcover
  | succ e ih =>
    rw [practical_prime_layer hc hp e]
    apply covered_union_image _ _ hp.pos _ hgap hcover ih
    apply Finset.disjoint_left.mpr
    intro d hd hdp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hdp
    exact (hp.coprime_iff_not_dvd.mp hcp.symm)
      ((dvd_mul_right p t).trans (Nat.mem_divisors.mp hd).1)

theorem whole_le_sigma {c : ℕ} (hc : 0 < c) : c ≤ σ 1 c := by
  rw [ArithmeticFunction.sigma_one_apply]
  exact Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_rfl, hc.ne'⟩)

theorem coprime_to_tail {c b t : ℕ} (ht : 0 < t) (hbound : t ≤ σ 1 c + 1)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ b → σ 1 c + 1 < p) : t.Coprime b := by
  by_contra h
  obtain ⟨p, hp, hpt, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact (not_lt_of_ge ((Nat.le_of_dvd ht hpt).trans hbound)) (hrough p hp hpb)

theorem practical_divisor_dvd_prefix {c b d : ℕ} (hc : 0 < c)
    (hd : positivePractical d) (hdiv : d ∣ c * b)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ b → σ 1 c + 1 < p) : d ∣ c := by
  have small (t : ℕ) (ht : 0 < t) (hsize : t ≤ σ 1 c + 1) (htd : t ∣ d) : t ∣ c :=
    (coprime_to_tail ht hsize hrough).dvd_of_dvd_mul_right (htd.trans hdiv)
  by_contra h
  have hsize : σ 1 c + 1 ≤ d := by
    by_contra! hdsmall
    exact h (small d hd.1 (by omega) dvd_rfl)
  obtain ⟨S, hS, hsum⟩ := hd.2 _ hsize
  have hsub : S ⊆ c.divisors := by
    intro x hx
    have hxdiv := Nat.mem_divisors.mp (hS hx)
    have hxle : x ≤ ∑ i ∈ S, i := Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hx
    exact Nat.mem_divisors.mpr ⟨small x (Nat.pos_of_dvd_of_pos hxdiv.1 hd.1) (hsum ▸ hxle) hxdiv.1, hc.ne'⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun i : ℕ => i) (by intros; omega)
  rw [← ArithmeticFunction.sigma_one_apply] at hle
  omega

theorem component_from_cover
    {n : ℕ} (hn : 0 < n) (hnot : ¬ positivePractical n)
    (b c : ℕ) (hcb : n = c * b) (hcop : c.Coprime b)
    (hcover : ∀ m, m ≤ ∑ d ∈ c.divisors, d → m ∈ subsetSums (c.divisors : Set ℕ)) :
    ∃ u v : ℕ, n = u * v ∧ 1 < v ∧ u.Coprime v ∧
      ∀ p : ℕ, p.Prime → p ∣ v → σ 1 u + 1 < p := by
  induction b using Nat.strong_induction_on generalizing c with
  | h b ih =>
    have hc : 0 < c := by by_contra! hz; simp_all
    have hb : 0 < b := by by_contra! hz; simp_all
    have hb1 : b ≠ 1 := by
      rintro rfl
      simp only [mul_one] at hcb
      subst n
      apply hnot
      refine ⟨hc, fun m hm => hcover m (hm.trans ?_)⟩
      simpa only [ArithmeticFunction.sigma_one_apply] using whole_le_sigma hc
    by_cases hr : ∀ p : ℕ, p.Prime → p ∣ b → σ 1 c + 1 < p
    · exact ⟨c, b, hcb, by omega, hcop, hr⟩
    push Not at hr
    obtain ⟨p, hp, hpb, hl⟩ := hr
    obtain ⟨e, t, hpt, hbt⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb.ne' p hp.ne_one
    have he : e ≠ 0 := by rintro rfl; simp_all
    have ht : 0 < t := by by_contra! hz; simp_all
    have hpow : 1 < p ^ e := one_lt_pow₀ hp.one_lt he
    have htb : t < b := by rw [hbt]; simpa using Nat.mul_lt_mul_of_pos_right hpow ht
    have htt : t ∣ b := by rw [hbt]; exact dvd_mul_left _ _
    have hcp := Nat.Coprime.coprime_dvd_right hpb hcop
    have hct := Nat.Coprime.coprime_dvd_right htt hcop
    have hptcop := hp.coprime_iff_not_dvd.mpr hpt
    apply ih t htb (c * p ^ e)
    · rw [hcb, hbt, Nat.mul_assoc]
    · exact hct.mul_left (hptcop.pow_left e)
    · exact cover_mul_prime_pow hc hp hcp (by simpa only [ArithmeticFunction.sigma_one_apply] using hl) hcover e

theorem has_practical_component {n : ℕ} (hn : 0 < n) (hnot : ¬ positivePractical n) :
    ∃ u v : ℕ, n = u * v ∧ 1 < v ∧ u.Coprime v ∧
      ∀ p : ℕ, p.Prime → p ∣ v → σ 1 u + 1 < p := by
  apply component_from_cover hn hnot n 1 (by simp) (by simp)
  intro m hm
  apply practical_one m
  simpa using hm

end PracticalComplements

namespace PracticalComplements

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private def fullCover (c : ℕ) : Prop :=
  ∀ m, m ≤ ∑ d ∈ c.divisors, d → m ∈ subsetSums (c.divisors : Set ℕ)

private theorem practical_of_cover {c : ℕ} (hc : 0 < c) (h : fullCover c) : practical c := by
  intro m hm
  exact h m (hm.trans (by simpa only [sigma_one_apply] using whole_le_sigma hc))

theorem practical_mul_small {m j : ℕ} (hm : practical m) (hm0 : 0 < m)
    (hj : 0 < j) (hjbound : j ≤ m) : practical (m*j) := by
  by_contra h
  obtain ⟨c,b,hcb,hbig,hcop,hrough⟩ := has_practical_component (Nat.mul_pos hm0 hj) (fun hh => h hh.2)
  have hc : 0 < c := by by_contra! hz; simp_all
  have hmc : m ∣ c := practical_divisor_dvd_prefix hc ⟨hm0,hm⟩
    (hcb ▸ dvd_mul_right m j) hrough
  have hjs : j ≤ σ 1 c+1 := by
    have := Nat.le_of_dvd hc hmc
    have := whole_le_sigma hc
    omega
  have hcop' : (m*j).Coprime b :=
    (Nat.Coprime.coprime_dvd_left hmc hcop).mul_left (coprime_to_tail hj hjs hrough)
  have hd : b ∣ m*j := hcb.symm ▸ dvd_mul_left b c
  have e := hcop'.gcd_eq_one
  rw [Nat.gcd_eq_right hd] at e
  omega

private theorem cover_two_pow (b : ℕ) : fullCover (2^b) := by
  have h1 : fullCover 1 := by
    intro m hm
    exact practical_one m (by simpa using hm)
  simpa only [fullCover, one_mul] using cover_mul_prime_pow (c := 1) (by decide) Nat.prime_two
    (by simp) (by simp) h1 b

theorem sigma_two_pow (b : ℕ) : σ 1 (2^b)+1 = 2*(2^b) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  simpa [pow_succ, Nat.mul_comm] using geom_sum_mul_add (1:ℕ) (b+1)

theorem practical_base (b a p : ℕ) (hp : p.Prime) (hsize : p ≤ 2*(2^b)) :
    practical (2^b*p^a) := by
  apply practical_of_cover (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hp.pos _))
  by_cases h : p = 2
  · subst p
    simpa only [← pow_add] using cover_two_pow (b+a)
  · have hcop : (2^b).Coprime p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h) |>.pow_left b
    exact cover_mul_prime_pow (pow_pos (by decide) _) hp hcop
      (by rwa [← sigma_one_apply, sigma_two_pow]) (cover_two_pow b) a

theorem not_practical_rough {t b : ℕ} (ht : 2*(2^b) < t) (h2 : ¬2^(b+1)∣t)
    (hOdd : ∀ r, r.Prime → r≠2 → r≤2*(2^b) → ¬r∣t) : ¬practical t := by
  intro hp
  have ht0 : 0 < t := by omega
  obtain ⟨e,u,hu,heu⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht0.ne' 2 (by decide)
  have heb : e ≤ b := by
    by_contra! h
    exact h2 ((pow_dvd_pow 2 h).trans (heu ▸ dvd_mul_right (2^e) u))
  have hpow : 2^e ≤ 2^b := Nat.pow_le_pow_right (by decide) heb
  have hs : ∀ r, r.Prime → r∣u → σ 1 (2^e)+1 < r := by
    intro r hr hd
    rw [sigma_two_pow]
    by_contra! h
    have hne : r ≠ 2 := fun he => hu (he ▸ hd)
    apply hOdd r hr hne (by omega)
    exact hd.trans (heu ▸ dvd_mul_left u (2^e))
  have hdiv : t ∣ 2^e := practical_divisor_dvd_prefix (pow_pos (by decide) _) ⟨ht0,hp⟩
    (dvd_of_eq heu) hs
  have := Nat.le_of_dvd (pow_pos (by decide) _) hdiv
  omega

end PracticalComplements

namespace PracticalPentagonal

open PracticalComplements ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- The unrestricted practical multiplier used in both pentagonal constructions. -/
theorem practical_mul_sigma {m j : ℕ} (hm : practical m) (hm0 : 0 < m)
    (hj : 0 < j) (h : j ≤ σ 1 m + 1) : practical (m*j) := by
  by_contra hnot
  obtain ⟨c,b,hcb,_,hcop,hrough⟩ :=
    has_practical_component (Nat.mul_pos hm0 hj) (fun hh => hnot hh.2)
  have hc : 0 < c := by by_contra! hz; simp_all
  have hmc : m ∣ c := practical_divisor_dvd_prefix hc ⟨hm0,hm⟩
    (hcb ▸ dvd_mul_right m j) hrough
  have hsig : σ 1 m ≤ σ 1 c := by
    simp only [sigma_one_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Nat.divisors_subset_of_dvd hc.ne' hmc) (by intros; omega)
  have hcop' : (m*j).Coprime b :=
    (Nat.Coprime.coprime_dvd_left hmc hcop).mul_left (coprime_to_tail hj (by omega) hrough)
  have hd : b ∣ m*j := hcb.symm ▸ dvd_mul_left b c
  have e := hcop'.gcd_eq_one
  rw [Nat.gcd_eq_right hd] at e
  omega

def eqn (n k : ℤ) : ℤ := 3*k^2-k-2*n

/-- Lift the pentagonal quadratic once, preserving the chosen class at the old modulus. -/
theorem lift_double {n k q : ℤ} (hq : 2 ∣ q) (h : q ∣ eqn n k) :
    ∃ k' : ℤ, q ∣ k'-k ∧ 2*q ∣ eqn n k' := by
  obtain ⟨v,hv⟩ := h
  by_cases he : 2 ∣ v
  · obtain ⟨t,ht⟩ := he
    exact ⟨k, by simp, ⟨t, by rw [hv, ht]; ring⟩⟩
  · obtain ⟨w,hw⟩ := hq
    have ht : v = 2*(v/2)+1 := by omega
    refine ⟨k+q, by simp, ⟨v/2+3*k+3*w, ?_⟩⟩
    calc
      eqn n (k+q) = eqn n k + q*(6*k+3*q-1) := by unfold eqn; ring
      _ = (2*q)*(v/2+3*k+3*w) := by rw [hv]; linear_combination q*ht + 3*q*hw

/-- A finite seed root yields a root at every dyadic scaling, in the same seed class. -/
theorem lift_dyadic {n k q : ℤ} (hq : 2 ∣ q) (h : q ∣ eqn n k) (e : ℕ) :
    ∃ k' : ℤ, q ∣ k'-k ∧ q*2^e ∣ eqn n k' := by
  induction e with
  | zero => exact ⟨k, by simp, by simpa using h⟩
  | succ e ih =>
    obtain ⟨x,hx,hr⟩ := ih
    obtain ⟨y,hy,hr'⟩ := lift_double (dvd_mul_of_dvd_left hq _) hr
    refine ⟨y, ?_, ?_⟩
    · have hxy : q ∣ y-x := (dvd_mul_right q (2^e)).trans hy
      simpa using dvd_add hxy hx
    · convert hr' using 1 <;> ring

end PracticalPentagonal

namespace HeptagonalAnnulus

open ArithmeticFunction PracticalComplements PracticalPentagonal
open scoped ArithmeticFunction.sigma

def G (k : ℤ) : ℤ := k*(5*k-3)/2

def residual (n : ℕ) (k : ℤ) : ℤ := 2*(n:ℤ)-k*(5*k-3)

def witness (n : ℕ) (k : ℤ) : Prop :=
  ∃ t : ℕ, 0<t ∧ practical t ∧ (n:ℤ)=(t:ℤ)+G k

private theorem sigma_scale {u v : ℕ} (hu : 0<u) (hv : 0<v) :
    v*σ 1 u ≤ σ 1 (v*u) := by
  let ds := u.divisors.image (v*·)
  have sub : ds ⊆ (v*u).divisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left v (Nat.dvd_of_mem_divisors hd), Nat.mul_pos hv hu |>.ne'⟩
  have he : ∑ y ∈ ds,y = v * ∑ x ∈ u.divisors,x := by
    rw [Finset.mul_sum]
    apply Finset.sum_image
    intro i _ j _ h
    exact Nat.mul_left_cancel hv h
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun y : ℕ => y) sub (by intros; omega)
  simpa only [sigma_one_apply,he] using hs

private theorem ratio_scale {d n : ℕ} (hd : 0<d) (hn : 0<n) (dvd : d∣n)
    (base : 499*d ≤ 200*σ 1 d) : 499*n ≤ 200*σ 1 n := by
  obtain ⟨z,rfl⟩ := dvd
  have hz0 : 0<z := Nat.pos_of_mul_pos_left hn
  have hs := sigma_scale hd hz0
  rw [Nat.mul_comm z d] at hs
  calc
    499*(d*z) = z*(499*d) := by ring
    _ ≤ z*(200*σ 1 d) := Nat.mul_le_mul_left z base
    _ = 200*(z*σ 1 d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hs

private theorem base_factorization (a b : ℕ) :
    σ 1 (2^a*5^b) = (∑ i ∈ Finset.range (a+1),2^i)*(∑ i ∈ Finset.range (b+1),5^i) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime
    (((by decide : Nat.Coprime 2 5).pow_left a).pow_right b),
    sigma_one_apply_prime_pow Nat.prime_two, sigma_one_apply_prime_pow Nat.prime_five]

private theorem seed_ratio : 499*(2^9*5^4) ≤ 200*σ 1 (2^9*5^4) := by
  rw [base_factorization]
  decide

private theorem smooth {a b : ℕ} (ha : 9 ≤ a) (hb : 4 ≤ b) :
    practical (2^a*5^b) ∧ 499*(2^a*5^b) ≤ 200 * σ 1 (2^a*5^b) := by
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  refine ⟨practical_base a b 5 (by decide) (by omega),?_⟩
  exact ratio_scale (by decide) (by positivity)
    (Nat.mul_dvd_mul (pow_dvd_pow 2 ha) (pow_dvd_pow 5 hb)) seed_ratio

private theorem lower_sq {x A : ℤ} (hA : 0≤A) (h : 10*x ≤ -A ∨ A ≤ 10*x) :
    A^2 ≤ 100*x^2 := by
  rcases h with h|h
  · nlinarith only [mul_nonneg (by omega : 0≤ -10*x-A) (by omega : 0≤ -10*x+A)]
  · nlinarith only [mul_nonneg (by omega : 0≤ 10*x-A) (by omega : 0≤10*x+A)]

private theorem numeric {n : ℕ} {M x : ℤ} (hm : 640000≤M)
    (lo : 5020020*M^2 ≤ 2000000*(n:ℤ)) (hi : 2000000*(n:ℤ) ≤ 5030045*M^2)
    (hleft : -M≤x) (hright : x≤M) :
    0 < residual n x ∧
    ((10*x ≤ -M ∨ M≤10*x) → 100*residual n x ≤ 499*M^2) ∧
    ((10*x ≤ -(9*M) ∨ 9*M≤10*x) → 400*residual n x ≤ 499*M^2) := by
  have hu : x^2 ≤ M^2 := by
    nlinarith only [mul_nonneg (by omega : 0≤M-x) (by omega : 0≤M+x)]
  have hh : 640000*M ≤ M^2 := by
    nlinarith only [mul_nonneg (by omega : 0≤M) (by omega : 0≤M-640000)]
  unfold residual
  refine ⟨?_,?_,?_⟩
  · nlinarith only [lo,hu,hh,hleft,hm]
  · intro h
    have hlow := lower_sq (by omega : 0≤M) h
    nlinarith only [hi,hlow,hh,hright,hm]
  · intro h
    have hlow := lower_sq (by omega : 0≤9*M) h
    nlinarith only [hi,hlow,hh,hright,hm]

private theorem from_divisor {n q : ℕ} {x : ℤ} (hq : 0<q) (hp : practical q)
    (hs : 499*q ≤ 200*σ 1 q) (hd : 2*(q:ℤ) ∣ residual n x)
    (hpos : 0 < residual n x) (hhi : 100*residual n x ≤ 499*(q:ℤ)^2) :
    ∃ t : ℕ, q∣t ∧ 0<t ∧ practical t ∧ (n:ℤ)=(t:ℤ)+G x := by
  obtain ⟨j,hj⟩ := hd
  have hqi : 0<(q:ℤ) := by exact_mod_cast hq
  have hjpos : 0<j := pos_of_mul_pos_right (hj ▸ hpos) (by positivity)
  have hsi : 499*(q:ℤ) ≤ 200*(σ 1 q:ℕ) := by exact_mod_cast hs
  have hbound : j ≤ (σ 1 q:ℕ) := by
    apply le_of_mul_le_mul_left (a:=200*(q:ℤ)) _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hsi hqi.le, hhi, hj,
      congrArg (100*·) hj]
  let u := j.toNat
  have hu : (u:ℤ)=j := Int.toNat_of_nonneg hjpos.le
  have hu0 : 0<u := by omega
  have hut : u≤σ 1 q+1 := by omega
  refine ⟨q*u,dvd_mul_right q u,Nat.mul_pos hq hu0,practical_mul_sigma hp hq hu0 hut,?_⟩
  rw [Nat.cast_mul,hu]
  unfold residual at hj
  unfold G
  have hformula : x*(5*x-3) = 2*((n:ℤ)-(q:ℤ)*j) := by linarith
  rw [hformula]
  omega

private theorem shift_dvd {n d : ℕ} {k t : ℤ} (hr : 2*((2*d:ℕ):ℤ) ∣ residual n k) :
    2*(d:ℤ) ∣ residual n (k+((2*d:ℕ):ℤ)*t) := by
  obtain ⟨z,hz⟩ := hr
  push_cast at hz ⊢
  refine ⟨2*z-t*(10*k+10*(d:ℤ)*t-3),?_⟩
  unfold residual at hz ⊢
  linear_combination hz

/-- A centered root gives a practical complement, keeping its parity. The output retains
the modulus and the signed index bounds needed to count many distinct representations. -/
theorem centered_root {n d : ℕ} (hm : 640000 ≤ 2*d)
    (hp : practical (2*d)) (hp' : practical d)
    (hs : 499*(2*d) ≤ 200 * σ 1 (2*d)) (hs' : 499*d ≤ 200*σ 1 d)
    (lo : 5020020*((2*d:ℕ):ℤ)^2 ≤ 2000000*(n:ℤ))
    (hi : 2000000*(n:ℤ) ≤ 5030045*((2*d:ℕ):ℤ)^2)
    (k : ℤ) (hl : -((2*d:ℕ):ℤ) ≤ k) (hu : k ≤ ((2*d:ℕ):ℤ))
    (hr : 2*((2*d:ℕ):ℤ) ∣ residual n k) :
    ∃ x : ℤ, ∃ q t : ℕ, x%2 = k%2 ∧ -((2*d:ℕ):ℤ) ≤ x ∧ x ≤ ((2*d:ℕ):ℤ) ∧
        (q=2*d ∨ q=d) ∧ q∣t ∧ 0<t ∧ practical t ∧ (n:ℤ)=(t:ℤ)+G x := by
  let M : ℤ := ((2*d:ℕ):ℤ)
  have hM : 640000 ≤ M := by dsimp [M]; exact_mod_cast hm
  have hd : 0<d := by omega
  change -M≤k at hl
  change k≤M at hu
  by_cases h : 10*k≤ -M ∨ M≤10*k
  · have hb := numeric hM lo hi hl hu
    obtain ⟨t,ht⟩ := from_divisor (by omega) hp hs hr hb.1 (hb.2.1 h)
    exact ⟨k,2*d,t,rfl,hl,hu,Or.inl rfl,ht⟩
  · obtain ⟨t,hl',hu',hfar⟩ : ∃ t : ℤ, -M≤k+M*t ∧ k+M*t≤M ∧
        (10*(k+M*t) ≤ -(9*M) ∨ 9*M≤10*(k+M*t)) := by
      by_cases hk : 0≤k
      · refine ⟨-1,?_,?_,Or.inl ?_⟩ <;> simp only [mul_neg_one] <;> omega
      · refine ⟨1,?_,?_,Or.inr ?_⟩ <;> simp only [mul_one] <;> omega
    have hb := numeric hM lo hi hl' hu'
    have he : M=2*(d:ℤ) := by simp [M]
    have hh := hb.2.2 hfar
    have hh' : 100*residual n (k+M*t) ≤ 499*(d:ℤ)^2 := by nlinarith only [hh,he,congrArg (·^2) he]
    obtain ⟨u,hut⟩ := from_divisor hd hp' hs' (shift_dvd (t:=t) hr) hb.1 hh'
    refine ⟨k+M*t,d,u,?_,hl',hu',Or.inr rfl,hut⟩
    rw [he,mul_assoc,Int.add_mul_emod_self_left]

/-- Smooth moduli in the annulus give two genuinely different heptagonal indices. -/
theorem two_representations {n a b : ℕ} (ha : 9≤a) (hb : 4≤b)
    (d : ℕ) (hdef : d=2^a*5^b)
    (lo : 5020020*((2*d:ℕ):ℤ)^2 ≤ 2000000*(n:ℤ))
    (hi : 2000000*(n:ℤ) ≤ 5030045*((2*d:ℕ):ℤ)^2)
    (roots : ∀ e : Fin 2, ∃ k : ℤ, k%2=e.val ∧ -((2*d:ℕ):ℤ) ≤ k ∧
         k ≤ ((2*d:ℕ):ℤ) ∧ 2*((2*d:ℕ):ℤ) ∣ residual n k) :
    ∃ x y : ℤ, x≠y ∧ witness n x ∧ witness n y := by
  have h1 := smooth ha hb
  have h2 := smooth (a:=a+1) (by omega) hb
  have hdouble : 2^(a+1)*5^b = 2*d := by rw [hdef,pow_succ]; ring
  rw [←hdef] at h1
  rw [hdouble] at h2
  have hl := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) ha)
      (Nat.pow_le_pow_right (by decide : 0<5) hb)
  have hm : 640000≤2*d := by rw [hdef]; omega
  have H (e : Fin 2) : ∃ x : ℤ, x%2=e.val ∧ witness n x := by
    obtain ⟨k,hk,hkl,hku,hr⟩ := roots e
    obtain ⟨x,q,t,he,_,_,_,_,ht,hp,eq⟩ := centered_root hm h2.1 h1.1 h2.2 h1.2 lo hi k hkl hku hr
    exact ⟨x,he.trans hk,t,ht,hp,eq⟩
  obtain ⟨x,hx,hrx⟩ := H 0
  obtain ⟨y,hy,hry⟩ := H 1
  exact ⟨x,y,by rintro rfl; omega,hrx,hry⟩

end HeptagonalAnnulus

namespace HeptagonalAnnulus

private def Raw (n : ℕ) (q : ℤ) (e : Fin 2) : Prop :=
  ∃ k : ℤ, k%2 = e.val ∧ q ∣ residual n k

private theorem start (n : ℕ) (e : Fin 2) : Raw n 2 e := by
  fin_cases e
  · exact ⟨0,by decide,(n:ℤ),by unfold residual; ring⟩
  · exact ⟨1,by decide,(n:ℤ)-1,by unfold residual; ring⟩

private theorem lift_two {n : ℕ} {q : ℤ} {e : Fin 2} (hq : 2∣q) (old : Raw n q e) :
    Raw n (2*q) e := by
  obtain ⟨k,hk,v,hv⟩ := old
  obtain ⟨d,hd⟩ := hq
  refine ⟨k+q*v,?_,v*(2-5*k-5*d*v),?_⟩
  · rw [hd,mul_assoc,Int.add_mul_emod_self_left,hk]
  · unfold residual at hv ⊢
    rw [hd] at hv ⊢
    linear_combination hv

private theorem lift_five {n : ℕ} {q : ℤ} {e : Fin 2} (old : Raw n q e) :
    Raw n (q*5) e := by
  obtain ⟨k,hk,v,hv⟩ := old
  refine ⟨k+2*(q*(-v)),?_, -v+4*k*v-4*q*v^2,?_⟩
  · rw [Int.add_mul_emod_self_left,hk]
  · unfold residual at hv ⊢
    linear_combination hv

private theorem raw_smooth (n a b : ℕ) (e : Fin 2) : Raw n (2*(2:ℤ)^a*5^b) e := by
  have two (i : ℕ) : Raw n (2*(2:ℤ)^i) e := by
    induction i with
    | zero => simpa using start n e
    | succ i ih =>
      have hh := lift_two (dvd_mul_right 2 ((2:ℤ)^i)) ih
      rwa [show 2*(2:ℤ)^(i+1)=2*(2*2^i) by rw [pow_succ]; ring]
  induction b with
  | zero => simpa using two a
  | succ b ih =>
    have hh := lift_five ih
    rwa [pow_succ,←mul_assoc]

/-- Both parities have a centered polynomial root modulo twice the smooth modulus. -/
theorem centered_roots (n a b : ℕ) (d : ℕ) (hdef : d=2^a*5^b) (e : Fin 2) :
    ∃ k : ℤ, k%2=e.val ∧ -((2*d:ℕ):ℤ) ≤ k ∧
      k ≤ ((2*d:ℕ):ℤ) ∧ 2*((2*d:ℕ):ℤ) ∣ residual n k := by
  let M : ℤ := ((2*d:ℕ):ℤ)
  have hm : 0 < M := by simp only [M,hdef, Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]; positivity
  have H := raw_smooth n (a+1) b e
  have hq : 2*(2:ℤ)^(a+1)*5^b=2*M := by simp [M,hdef,pow_succ]; ring
  rw [hq] at H
  obtain ⟨j,hj,v,hv⟩ := H
  let k := (j+M)%(2*M)-M
  let c := (j+M)/(2*M)
  have he : j=k+2*M*c := by
    have hem := Int.emod_add_mul_ediv (j+M) (2*M)
    dsimp [k,c]
    linarith
  have hl := Int.emod_nonneg (j+M) (by positivity : 2*M ≠ 0)
  have hu := Int.emod_lt_of_pos (j+M) (by positivity : 0<2*M)
  refine ⟨k,?_,by change -M≤k; dsimp [k]; omega,by change k≤M; dsimp [k]; omega,
    v+c*(10*k+10*M*c-3),?_⟩
  · calc
      k%2 = (k+2*M*c)%2 := by rw [mul_assoc,Int.add_mul_emod_self_left]
      _ = e.val := he ▸ hj
  · change residual n k = 2*M*_
    unfold residual at hv ⊢
    rw [he] at hv
    clear_value k c
    linear_combination hv

/-- The exact annulus gives two representations, without any hypotheses on the discriminant. -/
theorem annulus_witnesses {n a b : ℕ} (ha : 9≤a) (hb : 4≤b)
    (d : ℕ) (hdef : d=2^a*5^b)
    (lo : 5020020*((2*d:ℕ):ℤ)^2 ≤ 2000000*(n:ℤ))
    (hi : 2000000*(n:ℤ) ≤ 5030045*((2*d:ℕ):ℤ)^2) :
    ∃ x y : ℤ, x≠y ∧ witness n x ∧ witness n y :=
  two_representations ha hb d hdef lo hi (centered_roots n a b d hdef)

private theorem twice_G (k : ℤ) : 2*G k=k*(5*k-3) := by
  have he : (k*(5*k-3))%2=0 := by
    rw [Int.mul_emod k (5*k-3), Int.sub_emod (5*k) 3, Int.mul_emod 5 k]
    have h := Int.emod_nonneg k (by decide : (2:ℤ)≠0)
    have h' := Int.emod_lt_of_pos k (by decide : (0:ℤ)<2)
    rcases (show k%2=0 ∨ k%2=1 by omega) with h|h <;> rw [h] <;> decide
  unfold G
  omega

/-- Distinct signed indices give distinct polygonal summands and hence different complements. -/
theorem G_injective : Function.Injective G := by
  intro x y h
  have hprod : (x-y)*(5*(x+y)-3)=0 := by
    linear_combination (twice_G y) - (twice_G x) + 2*h
  rcases mul_eq_zero.mp hprod with h|h <;> omega

theorem distinct_complements {n a b : ℕ} (ha : 9≤a) (hb : 4≤b)
    (d : ℕ) (hdef : d=2^a*5^b)
    (lo : 5020020*((2*d:ℕ):ℤ)^2 ≤ 2000000*(n:ℤ))
    (hi : 2000000*(n:ℤ) ≤ 5030045*((2*d:ℕ):ℤ)^2) :
    ∃ (x y : ℤ) (t u : ℕ), x≠y ∧ t≠u ∧ 0<t ∧ 0<u ∧
      PracticalComplements.practical t ∧ PracticalComplements.practical u ∧
      (n:ℤ)=(t:ℤ)+G x ∧ (n:ℤ)=(u:ℤ)+G y := by
  obtain ⟨x,y,hxy,⟨t,ht,pt,ex⟩,u,hu,pu,ey⟩ := annulus_witnesses ha hb d hdef lo hi
  refine ⟨x,y,t,u,hxy,?_,ht,hu,pt,pu,ex,ey⟩
  rintro rfl
  exact hxy (G_injective (by omega))

end HeptagonalAnnulus

namespace HeptagonalAnnulus

open ArithmeticFunction PracticalComplements PracticalPentagonal
open scoped ArithmeticFunction.sigma

theorem smoothSigma_eq (a b : ℕ) : smoothSigma a b = σ 1 (2^a*5^b) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime
    (((by decide : Nat.Coprime 2 5).pow_left a).pow_right b)]
  have h2 := PracticalComplements.sigma_two_pow a
  have h5 : (σ 1 (5^b))*4+1=5^(b+1) := by
    rw [sigma_one_apply_prime_pow Nat.prime_five]
    exact geom_sum_mul_add (4:ℕ) (b+1)
  unfold smoothSigma
  congr 1
  · rw [pow_succ]; omega
  · omega

private theorem sigma_double_tail {m : ℕ} (hm : 0 < m) : 2*(σ 1 m)+1 ≤ σ 1 (2*m) := by
  simp only [sigma_one_apply]
  let ds := m.divisors.image (2*·)
  have hsub : insert 1 ds ⊆ (2*m).divisors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, by positivity⟩
    · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 2 (Nat.mem_divisors.mp hd).1, by positivity⟩
  have hnot : 1 ∉ ds := by
    intro h
    obtain ⟨d,_,hd⟩ := Finset.mem_image.mp h
    omega
  have hsum : (∑ d ∈ ds, d) = 2*∑ d ∈ m.divisors, d := by
    unfold ds
    rw [Finset.sum_image, Finset.mul_sum]
    intro u _ v _ he
    exact Nat.mul_left_cancel (by decide : 0 < 2) he
  calc
    _ = ∑ d ∈ insert 1 ds, d := by rw [Finset.sum_insert hnot, hsum]; omega
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; omega)

theorem dyadic_capacity (h : ℕ) {q : ℕ} (hq : 0 < q) :
    2^h*(σ 1 q+1) ≤ σ 1 (2^h*q)+1 := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hd := sigma_double_tail (m:=2^h*q) (by positivity)
    rw [show (2:ℕ)^(h+1)=2*2^h by rw [pow_succ]; ring,mul_assoc,mul_assoc]
    omega

private theorem mono_quad {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) :
    5*a^2-3*a ≤ 5*b^2-3*b := by
  by_cases hz : b=0
  · have : a=0 := by omega
    simp [hz,this]
  · have hh := mul_nonneg (by omega : 0 ≤ b-a) (by omega : 0 ≤ 5*(b+a)-3)
    nlinarith only [hh]

/-- An interval certified at one scale controls both signs after every dyadic dilation. -/
theorem radial_bounds {n : ℕ} {s l h r q cap k : ℤ} (hs : 1 ≤ s) (hr : 0 ≤ r)
    (lo : 5*(s*l)^2 ≤ 2*(n:ℤ)) (hi : 2*(n:ℤ) ≤ 5*(s*h)^2)
    (coeff : 5*h^2+3*r ≤ 5*r^2+2*q*cap)
    (inner : s*r ≤ |k|) (outer : |k| ≤ s*(l-1)) :
    0 < residual n k ∧ residual n k ≤ 2*(s*q)*(s*cap) := by
  have hu : |k|+1 ≤ s*l := by nlinarith only [outer,hs]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ |k|+1) hu 2
  have hcorr := mul_nonneg (mul_nonneg (by omega : 0 ≤ s) (by omega : 0 ≤ s-1)) hr
  have hmono := mono_quad (a:=s*r) (b:=|k|) (by positivity) inner
  have hscale := mul_le_mul_of_nonneg_right coeff (sq_nonneg s)
  have hsqk : |k|^2=k^2 := sq_abs k
  have h1 := neg_abs_le k
  have h2 := le_abs_self k
  have h3 := abs_nonneg k
  unfold residual
  constructor
  · nlinarith only [hsq,lo,hsqk,h1,h3]
  · nlinarith only [hi,hscale,hmono,hcorr,hsqk,h2]

theorem witness_of_capacity {n q : ℕ} {k : ℤ} (hq : 0 < q) (p : practical q)
    (hd : 2*(q:ℤ) ∣ residual n k) (hp : 0 < residual n k)
    (hu : residual n k ≤ 2*(q:ℤ)*((σ 1 q:ℕ)+1)) : witness n k := by
  obtain ⟨j,hj⟩ := hd
  have hqi : 0 < (q:ℤ) := by exact_mod_cast hq
  have hjp : 0 < j := pos_of_mul_pos_right (hj ▸ hp) (by positivity)
  rw [hj] at hu
  have hbound := le_of_mul_le_mul_left hu (by positivity : 0 < 2*(q:ℤ))
  let t := j.toNat
  have ht : (t:ℤ)=j := Int.toNat_of_nonneg hjp.le
  have htn : 0 < t := by omega
  refine ⟨q*t,Nat.mul_pos hq htn,practical_mul_sigma p hq htn (by omega),?_⟩
  rw [Nat.cast_mul,ht]
  unfold residual at hj
  unfold G
  rw [show k*(5*k-3)=2*((n:ℤ)-(q:ℤ)*j) by linarith]
  omega

end HeptagonalAnnulus

namespace HeptagonalAnnulus

open ArithmeticFunction PracticalComplements
open scoped ArithmeticFunction.sigma

/-- Beside the scaled divisors, the divisor t-1 supplies the whole additive slack. -/
theorem capacity_of_pred_dvd {m t : ℕ} (hm : 0 < m) (ht : 2 ≤ t) (hdiv : t-1 ∣ m) :
    t * (σ 1 m + 1) ≤ σ 1 (t*m) + 1 := by
  let ds := m.divisors.image (t*·)
  have ht0 : 0 < t := by omega
  have hsub : insert (t-1) ds ⊆ (t*m).divisors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right hdiv t, (Nat.mul_pos ht0 hm).ne'⟩
    · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left t (Nat.dvd_of_mem_divisors hd),
        (Nat.mul_pos ht0 hm).ne'⟩
  have hnot : t-1 ∉ ds := by
    intro h
    obtain ⟨d,_,hd⟩ := Finset.mem_image.mp h
    have hbig := Nat.le_of_dvd (by omega : 0 < t-1) (show t ∣ t-1 from ⟨d,hd.symm⟩)
    omega
  have hsum : (∑ d ∈ ds, d) = t * ∑ d ∈ m.divisors, d := by
    unfold ds
    rw [Finset.sum_image, Finset.mul_sum]
    intro a _ b _ he
    exact Nat.mul_left_cancel ht0 he
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun x : ℕ => x) hsub (by intros; omega)
  rw [Finset.sum_insert hnot, hsum] at hh
  simp only [sigma_one_apply, Nat.mul_add, Nat.mul_one]
  omega

theorem power_capacity_of_pred_dvd {m t : ℕ} (hm : 0 < m) (ht : 2 ≤ t) (hdiv : t-1 ∣ m) (b : ℕ) :
    t^b * (σ 1 m+1) ≤ σ 1 (t^b*m)+1 := by
  have ht0 : 0 < t := by omega
  induction b with
  | zero => simp
  | succ b ih =>
    have hstep := capacity_of_pred_dvd (m:=t^b*m) (t:=t) (by positivity) ht
      (dvd_mul_of_dvd_right hdiv _)
    rw [show t^(b+1)=t*t^b by rw [pow_succ]; ring, mul_assoc, mul_assoc]
    exact (Nat.mul_le_mul_left t ih).trans hstep

theorem smooth_capacity {e : ℕ} (he : 2≤e) (f a b : ℕ) :
    (2^a*5^b) * (σ 1 (2^e*5^f)+1) ≤ σ 1 ((2^a*5^b)*(2^e*5^f))+1 := by
  have h4 : 4 ∣ 2^e*5^f := dvd_mul_of_dvd_left (pow_dvd_pow (2:ℕ) he) _
  have h5 := power_capacity_of_pred_dvd (t:=5) (m:=2^e*5^f) (by positivity) (by decide) h4 b
  have h2 := dyadic_capacity a (q:=5^b*(2^e*5^f)) (by positivity)
  rw [mul_assoc, mul_assoc]
  exact (Nat.mul_le_mul_left _ h5).trans h2

theorem smooth_product_practical {e : ℕ} (he : 2≤e) (f a b : ℕ) :
    practical ((2^a*5^b)*(2^e*5^f)) := by
  have h4 : 4 ≤ 2^(e+a) := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 2≤e+a)
  rw [show (2^a*5^b)*(2^e*5^f)=2^(e+a)*5^(f+b) by rw [pow_add,pow_add]; ring]
  exact practical_base _ _ _ Nat.prime_five (by omega)

end HeptagonalAnnulus

namespace HeptagonalAnnulus.Joined

/-- The common period of the two roots, with at least one factor of two. -/
def period (a b : ℕ) : ℤ := 2^(a+1)*(5:ℤ)^b

theorem period_pos (a b : ℕ) : 0 < period a b := by unfold period; positivity

theorem period_five (a b : ℕ) : period a (b+1)=5*period a b := by
  unfold period; rw [pow_succ 5]; ring

theorem two_dvd_period (a b : ℕ) : 2 ∣ period a b := by
  refine ⟨(2:ℤ)^a*5^b,?_⟩; unfold period; rw [pow_succ]; ring

theorem residual_modEq (n : ℕ) {w x y : ℤ} (h : x ≡ y [ZMOD w]) :
    residual n x ≡ residual n y [ZMOD w] :=
  Int.ModEq.rfl.sub (h.mul ((h.mul_left 5).sub Int.ModEq.rfl))

/-- Representatives of opposite parity, both roots of the actual input polynomial. -/
structure Pair (n a b : ℕ) (x y : ℤ) : Prop where
  xlo : 0 ≤ x
  xhi : x < period a b
  ylo : 0 ≤ y
  yhi : y < period a b
  parity : x%2≠y%2
  xroot : period a b ∣ residual n x
  yroot : period a b ∣ residual n y

private theorem phase (n a b : ℕ) (e : Fin 2) :
    ∃ x : ℤ, 0≤x ∧ x<period a b ∧ x%2=e.val ∧ period a b ∣ residual n x := by
  let m := 2^a*5^b
  have conv : ((2*m:ℕ):ℤ)=period a b := by dsimp [m,period]; rw [pow_succ]; ring
  obtain ⟨k,hk,_,_,hd⟩ := centered_roots n a b m rfl e
  rw [conv] at hd
  let z := k%period a b
  have hc : z ≡ k [ZMOD period a b] := Int.mod_modEq _ _
  exact ⟨z,Int.emod_nonneg _ (period_pos a b).ne',Int.emod_lt_of_pos _ (period_pos a b),
    (hc.of_dvd (two_dvd_period a b)).eq.trans hk,
    (residual_modEq n hc).dvd_iff.2 ((dvd_mul_left (period a b) 2).trans hd)⟩

theorem exists_pair (n a b : ℕ) : ∃ x y, Pair n a b x y := by
  obtain ⟨x,hx0,hxp,hxe,hxr⟩ := phase n a b 0
  obtain ⟨y,hy0,hyp,hye,hyr⟩ := phase n a b 1
  refine ⟨x,y,hx0,hxp,hy0,hyp,?_,hxr,hyr⟩
  change x%2=0 at hxe
  change y%2=1 at hye
  omega

theorem Pair.swap {n a b : ℕ} {x y : ℤ} (H : Pair n a b x y) : Pair n a b y x :=
  ⟨H.ylo,H.yhi,H.xlo,H.xhi,H.parity.symm,H.yroot,H.xroot⟩

/-- The two equations used to enumerate the diagonal, with no primality oracle. -/
theorem Pair.diagonal {n a b : ℕ} {x y : ℤ} (H : Pair n a b x y) :
    (2:ℤ)^(a+1) ∣ 5*(x+y)-3 ∧ (5:ℤ)^b ∣ 2*x-(x+y) := by
  have hd : period a b ∣ (x-y)*(5*(x+y)-3) := by
    rw [show (x-y)*(5*(x+y)-3)=residual n y-residual n x by unfold residual; ring]
    exact dvd_sub H.yroot H.xroot
  have cop2 : IsCoprime (2:ℤ) (x-y) := by
    refine ⟨-((x-y)/2),1,?_⟩
    have hp := H.parity
    omega
  have cop5 : IsCoprime (5:ℤ) (5*(x+y)-3) := ⟨2-3*(x+y),3,by ring⟩
  have p2 : (2:ℤ)^(a+1) ∣ period a b := dvd_mul_right _ _
  have p5 : (5:ℤ)^b ∣ period a b := dvd_mul_left _ _
  refine ⟨cop2.pow_left.dvd_of_dvd_mul_left (p2.trans hd),?_⟩
  rw [show 2*x-(x+y)=x-y by ring]
  exact cop5.pow_left.dvd_of_dvd_mul_right (p5.trans hd)

/-- Reducing the longer representatives gives the preceding CRT branch. -/
theorem Pair.reduce_five {n a b : ℕ} {X Y : ℤ} (H : Pair n a (b+1) X Y) :
    Pair n a b (X%period a b) (Y%period a b) := by
  let P := period a b
  have hpos : 0<P := period_pos a b
  have hd : P ∣ period a (b+1) := by rw [period_five]; exact dvd_mul_left _ _
  have hx : X%P ≡ X [ZMOD P] := Int.mod_modEq _ _
  have hy : Y%P ≡ Y [ZMOD P] := Int.mod_modEq _ _
  exact ⟨Int.emod_nonneg _ hpos.ne',Int.emod_lt_of_pos _ hpos,Int.emod_nonneg _ hpos.ne',
    Int.emod_lt_of_pos _ hpos,by
      change (X%P)%2≠(Y%P)%2
      rw [(hx.of_dvd (two_dvd_period a b)).eq,(hy.of_dvd (two_dvd_period a b)).eq]
      exact H.parity,
    (residual_modEq n hx).dvd_iff.2 (hd.trans H.xroot),
    (residual_modEq n hy).dvd_iff.2 (hd.trans H.yroot)⟩

theorem bounded_lift {P X : ℤ} (hp : 0<P) (lo : 0≤X) (hi : X<5*P) :
    ∃ idx : ℤ, 0 ≤ idx ∧ idx < 5 ∧ X = X % P + idx * P := by
  exact ⟨X/P,Int.ediv_nonneg lo hp.le,(Int.ediv_lt_iff_lt_mul hp).2 hi,
    by rw [mul_comm (X/P) P,Int.emod_add_mul_ediv]⟩

theorem Pair.lift_indices {n a b : ℕ} {X Y : ℤ} (H : Pair n a (b+1) X Y) :
    let P := period a b
    ∃ idx jdx : ℤ, 0 ≤ idx ∧ idx < 5 ∧ 0 ≤ jdx ∧ jdx < 5 ∧ X = X % P + idx * P ∧
      Y = Y % P + jdx * P ∧ X + Y = (X%P + Y%P) + (idx+jdx)*P := by
  let P := period a b
  obtain ⟨i,hi,hi5,hx⟩:=bounded_lift (period_pos a b) H.xlo (period_five a b ▸ H.xhi)
  obtain ⟨j,hj,hj5,hy⟩:=bounded_lift (period_pos a b) H.ylo (period_five a b ▸ H.yhi)
  refine ⟨i,j,hi,hi5,hj,hj5,hx,hy,?_⟩
  linear_combination hx+hy

/-- The final ordinary arithmetic progression in the finite checker. -/
theorem input_modEq {n : ℕ} {M z : ℤ} (h : 2*M ∣ residual n z) :
    (n:ℤ) ≡ G z [ZMOD M] := by
  obtain ⟨s,hs⟩:=h
  have he : z*(5*z-3)=2*((n:ℤ)-M*s) := by unfold residual at hs; linarith
  unfold G
  rw [he,Int.mul_ediv_cancel_left _ (by decide : (2:ℤ)≠0)]
  exact Int.modEq_iff_dvd.2 ⟨-s,by ring⟩

end HeptagonalAnnulus.Joined

namespace HeptagonalAnnulus

private noncomputable def step : ℝ := (2:ℝ)^1493 / 5^643

private theorem step_bounds :
    1 < step ∧ 1002*step ≤ 1003 ∧ 2 ≤ step^8192 := by
  have dpos : (0:ℝ)<5^643 := by positivity
  have small : (8193:ℕ)*5^643 ≤ 8192*2^1493 := by decide +kernel
  have large : (1002:ℕ)*2^1493 ≤ 1003*5^643 := by decide +kernel
  have small' : (8193:ℝ)*5^643 ≤ 8192*2^1493 := by exact_mod_cast small
  have large' : (1002:ℝ)*2^1493 ≤ 1003*5^643 := by exact_mod_cast large
  have lower : 1+(1:ℝ)/8192 ≤ step := by
    apply (le_div_iff₀ dpos).2
    rw [show (1:ℝ)+1/8192=8193/8192 by norm_num,div_mul_eq_mul_div]
    exact (div_le_iff₀ (by norm_num)).2 (by simpa only [mul_comm (2^1493 : ℝ)] using small')
  have upper : 1002*step ≤ 1003 := by
    unfold step
    rw [←mul_div_assoc]
    exact (div_le_iff₀ dpos).2 large'
  refine ⟨lt_of_lt_of_le (by norm_num) lower,upper,?_⟩
  calc
    (2:ℝ) = 1+(8192:ℕ)*((1:ℝ)/8192) := by norm_num
    _ ≤ (1+(1:ℝ)/8192)^8192 := one_add_mul_le_pow (by norm_num) 8192
    _ ≤ step^8192 := pow_le_pow_left₀ (by norm_num) lower _

/-- One short geometric progression covers an octave. Doubling covers every later octave. -/
private theorem octave {g B R : ℝ} (hg : 1<g) (hover : 1002*g≤1003)
    (hfull : 2≤g^8192) (hB : 0<B) (hR : 1002*B≤1000*R) :
    ∃ t j : ℕ, j ≤ 8192 ∧
      1002*(B*((2:ℝ)^t*g^j)) ≤ 1000*R ∧ 1000*R ≤ 1003*(B*((2:ℝ)^t*g^j)) := by
  let Z := 1000*R/(1002*B)
  have hgpos : 0<g := lt_trans zero_lt_one hg
  have hd : 0<1002*B := by positivity
  have hZ : 1≤Z := (one_le_div hd).2 hR
  obtain ⟨t,ht,ht'⟩ := exists_nat_pow_near hZ (by norm_num : (1:ℝ)<2)
  have htpos : 0<(2:ℝ)^t := by positivity
  have hq : 1≤ Z/(2:ℝ)^t := (one_le_div htpos).2 ht
  have hq' : Z/(2:ℝ)^t < 2 := (div_lt_iff₀ htpos).2 (by simpa [pow_succ,mul_comm] using ht')
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hq hg
  have hjmax : j ≤ 8192 := by
    by_contra! h
    have hle := pow_le_pow_right₀ hg.le h.le
    linarith only [hfull,hle,hj,hq']
  have ll := (le_div_iff₀ hd).1 ((le_div_iff₀ htpos).1 hj)
  have hh := (div_lt_iff₀ hd).1 ((div_lt_iff₀ htpos).1 hj')
  refine ⟨t,j,hjmax,?_,?_⟩
  · calc
      1002*(B*((2:ℝ)^t*g^j)) = g^j*(2:ℝ)^t*(1002*B) := by ring
      _ ≤ 1000*R := ll
  · calc
      1000*R ≤ g^(j+1)*(2:ℝ)^t*(1002*B) := hh.le
      _ = (1002*g)*(B*((2:ℝ)^t*g^j)) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hover (by positivity)

/-- One exchange removes 643 factors of 5 and replaces them by 1493 factors of 2. -/
private theorem exchange (j K t : ℕ) (hj : j≤K) (A B : ℝ) (hB : B ≠ 0) :
    (2*A^9*B^(4+643*K))*(A^t*(A^1493/B^643)^j) =
      2*(A^(9+t+1493*j)*B^(4+643*(K-j))) := by
  have hsplit : 4+643*K=(4+643*(K-j))+643*j := by omega
  rw [hsplit,pow_add B,div_pow,←pow_mul,←pow_mul,pow_add A (9+t),pow_add A 9]
  field_simp

/-- The initial radius scale is explicit; the large exponent is never numerically expanded. -/
noncomputable def initialScale : ℝ := 2*(2:ℝ)^9*5^(4+643*8192)

theorem smooth_annuli {R : ℝ} (hR : 1002*initialScale ≤ 1000*R) :
    ∃ a b : ℕ, 9≤a ∧ 4≤b ∧
      1002*(2*((2:ℝ)^a*5^b)) ≤ 1000*R ∧
      1000*R ≤ 1003*(2*((2:ℝ)^a*5^b)) := by
  have H := step_bounds
  have hpos : 0 < initialScale := by unfold initialScale; positivity
  obtain ⟨t,j,hj,lo,hi⟩ := octave H.1 H.2.1 H.2.2 hpos hR
  have E := exchange j 8192 t hj (2:ℝ) (5:ℝ) (by norm_num)
  change initialScale*(2^t*step^j)=_ at E
  rw [E] at lo hi
  exact ⟨9+t+1493*j,4+643*(8192-j),by omega,by omega,lo,hi⟩

def TwoPractical (n : ℕ) : Prop :=
  ∃ (x y : ℤ) (t u : ℕ), x≠y ∧ t≠u ∧ 0<t ∧ 0<u ∧
    PracticalComplements.practical t ∧ PracticalComplements.practical u ∧
    (n:ℤ)=(t:ℤ)+G x ∧ (n:ℤ)=(u:ℤ)+G y

/-- An explicit sufficient threshold for two different positive practical complements. -/
theorem two_practical_of_large {n : ℕ} (hlower : 5*(1002*initialScale)^2 ≤ 2000000*(n:ℝ)) :
    TwoPractical n := by
  let U := 1002*initialScale
  have hn' : 5*U^2 ≤ 2000000*(n:ℝ) := hlower
  let R := Real.sqrt (2*(n:ℝ)/5)
  have hsq : R^2=2*(n:ℝ)/5 := Real.sq_sqrt (by positivity)
  have hR : 0≤R := Real.sqrt_nonneg _
  have hr : U≤1000*R := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    nlinarith only [hsq,hn']
  obtain ⟨a,b,ha,hb,hl,hu⟩ := smooth_annuli hr
  let d : ℕ := 2^a*5^b
  have hm : ((2*d:ℕ):ℝ)=2*((2:ℝ)^a*5^b) := by simp [d]
  rw [←hm] at hl hu
  have hll := pow_le_pow_left₀ (by positivity) hl 2
  have huu := pow_le_pow_left₀ (by positivity) hu 2
  have low : (5020020:ℝ)*((2*d:ℕ):ℝ)^2≤2000000*(n:ℝ) := by nlinarith only [hll,hsq]
  have high : (2000000:ℝ)*(n:ℝ)≤5030045*((2*d:ℕ):ℝ)^2 := by nlinarith only [huu,hsq]
  exact distinct_complements ha hb d rfl (by exact_mod_cast low) (by exact_mod_cast high)

/-- Every sufficiently large integer has two different positive practical complements. -/
theorem eventual_two_practical : ∃ N : ℕ, ∀ n : ℕ, N≤n → TwoPractical n := by
  obtain ⟨N,hN⟩ := exists_nat_ge (5*(1002*initialScale)^2 / 2000000)
  refine ⟨N,fun n hn => two_practical_of_large ?_⟩
  have h := hN.trans (show (N:ℝ)≤(n:ℝ) by exact_mod_cast hn)
  simpa only [mul_comm _ (2000000:ℝ)] using (div_le_iff₀ (by norm_num)).mp h

end HeptagonalAnnulus

namespace HeptagonalAnnulus.Joined

theorem two_of_indices {n : ℕ} {x y : ℤ} (hne : x≠y) (hx : witness n x) (hy : witness n y) :
    TwoPractical n := by
  obtain ⟨t,ht,pt,ex⟩:=hx
  obtain ⟨u,hu,pu,ey⟩:=hy
  refine ⟨x,y,t,u,hne,?_,ht,hu,pt,pu,ex,ey⟩
  rintro rfl
  exact hne (G_injective (by omega))

/-- Numeric depth tables need only these two lower bounds outside their retained holes. -/
structure BankSound (n : ℕ) (P : ℤ) (zero one : ℤ → Prop) : Prop where
  one_hit {z : ℤ} : 0≤z → z<P → P ∣ residual n z → ¬zero z →
    ∃ k : ℤ, k%2=z%2 ∧ witness n k
  two_hits {z : ℤ} : 0≤z → z<P → P ∣ residual n z → ¬one z → TwoPractical n

def viable (zero one : ℤ → Prop) (x y : ℤ) : Prop :=
  (zero x ∧ one y) ∨ (one x ∧ zero y)

theorem viable_comm {z o : ℤ → Prop} {x y : ℤ} : viable z o x y ↔ viable z o y x := by
  unfold viable; tauto

/-- Every failing pair occurs in at least one of the two orientations checked in code. -/
theorem BankSound.low_pair {n : ℕ} {P x y : ℤ} {zero one : ℤ→Prop}
    (cert : BankSound n P zero one) (hn : ¬TwoPractical n) (hx : 0≤x) (hx' : x<P)
    (hy : 0≤y) (hy' : y<P) (hrx : P∣residual n x) (hry : P∣residual n y)
    (parity : x%2≠y%2) : viable zero one x y := by
  classical
  have ox : one x := Classical.byContradiction fun h => hn (cert.two_hits hx hx' hrx h)
  have oy : one y := Classical.byContradiction fun h => hn (cert.two_hits hy hy' hry h)
  by_cases zx : zero x
  · exact Or.inl ⟨zx,oy⟩
  refine Or.inr ⟨ox,?_⟩
  by_contra zy
  obtain ⟨k,pk,wk⟩:=cert.one_hit hx hx' hrx zx
  obtain ⟨j,pj,wj⟩:=cert.one_hit hy hy' hry zy
  exact hn (two_of_indices (by rintro rfl; exact parity (pk.symm.trans pj)) wk wj)

/-- A bank period dividing the common period tests the reduced representatives. -/
theorem BankSound.project {n a b : ℕ} {x y P : ℤ} {z o : ℤ→Prop}
    (cert : BankSound n P z o) (hn : ¬TwoPractical n) (H : Pair n a b x y)
    (hp : 0<P) (even : 2∣P) (div : P∣period a b) : viable z o (x%P) (y%P) := by
  have cx:=Int.mod_modEq x P
  have cy:=Int.mod_modEq y P
  apply cert.low_pair hn (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp)
    (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp)
    ((residual_modEq n cx).dvd_iff.2 (div.trans H.xroot))
    ((residual_modEq n cy).dvd_iff.2 (div.trans H.yroot))
  simpa only [(cx.of_dvd even).eq,(cy.of_dvd even).eq] using H.parity

theorem BankSound.two_of_no_holes {n a b : ℕ} {zero one : ℤ→Prop}
    (cert : BankSound n (period a b) zero one)
    (nohole : ∀ z : ℤ, ¬zero z) : TwoPractical n := by
  obtain ⟨x,y,H⟩ := exists_pair n a b
  by_contra contrary
  rcases cert.low_pair contrary H.xlo H.xhi H.ylo H.yhi H.xroot H.yroot H.parity with h|h
  · exact nohole x h.1
  · exact nohole y h.2

/-- A coordinate and the sum of the two coordinates identify a point on one diagonal. -/
abbrev Lines := Set (ℤ × ℤ)

def Captures (n a b : ℕ) (S : Lines) : Prop :=
  ∀ x y, Pair n a b x y → (x,x+y) ∈ S ∨ (y,x+y) ∈ S

theorem Captures.mono {n a b : ℕ} {S U : Lines} (c : Captures n a b S) (h : S⊆U) :
    Captures n a b U := fun x y p => (c x y p).imp (fun v=>h v) (fun v=>h v)

def starts (a b : ℕ) (z o : ℤ→Prop) : Lines := {v |
  0≤v.1 ∧ v.1<period a b ∧ 0≤v.2-v.1 ∧ v.2-v.1<period a b ∧
  (2:ℤ)^(a+1) ∣ 5*v.2-3 ∧ (5:ℤ)^b ∣ 2*v.1-v.2 ∧ z v.1 ∧ o (v.2-v.1)}

theorem starts_capture {n a b : ℕ} {z o : ℤ→Prop} (cert : BankSound n (period a b) z o)
    (hn : ¬TwoPractical n) : Captures n a b (starts a b z o) := by
  have orient (x y : ℤ) (H : Pair n a b x y) (hx : z x) (hy : o y) :
      (x,x+y)∈starts a b z o := by
    change 0≤x ∧ x<_ ∧ 0≤x+y-x ∧ x+y-x<_ ∧ _
    rw [add_sub_cancel_left]
    exact ⟨H.xlo,H.xhi,H.ylo,H.yhi,H.diagonal.1,H.diagonal.2,hx,hy⟩
  intro x y H
  obtain h|h := cert.low_pair hn H.xlo H.xhi H.ylo H.yhi H.xroot H.yroot H.parity
  · exact Or.inl (orient x y H h.1 h.2)
  · exact Or.inr (by simpa only [add_comm y x] using orient y x H.swap h.2 h.1)

def liftLines (a b : ℕ) (S : Lines) (guard : ℤ→ℤ→Prop) : Lines := {v |
  ∃ w ∈ S, ∃ idx jdx : ℤ, 0 ≤ idx ∧ idx < 5 ∧ 0 ≤ jdx ∧ jdx < 5 ∧
    v.1=w.1+idx*period a b ∧ v.2=w.2+(idx+jdx)*period a b ∧
    (5:ℤ)^(b+1)∣2*v.1-v.2 ∧ guard v.1 (v.2-v.1)}

theorem lift_capture {n a b : ℕ} {S : Lines} {guard : ℤ→ℤ→Prop}
    (old : Captures n a b S) (keep : ∀ x y, Pair n a (b+1) x y → guard x y) :
    Captures n a (b+1) (liftLines a b S guard) := by
  have orient (x y : ℤ) (H : Pair n a (b+1) x y)
      (hw : (x%period a b,x%period a b+y%period a b)∈S) :
      (x,x+y) ∈ liftLines a b S guard := by
    obtain ⟨i,j,hi,hi5,hj,hj5,hx,_,hc⟩:=H.lift_indices
    refine ⟨_,hw,i,j,hi,hi5,hj,hj5,hx,hc,H.diagonal.2,?_⟩
    simpa only [add_sub_cancel_left] using keep x y H
  intro x y H
  obtain h|h:=old _ _ H.reduce_five
  · exact Or.inl (orient x y H h)
  · have hh := orient y x H.swap (by simpa only [add_comm (y%period a b) (x%period a b)] using h)
    exact Or.inr (by simpa only [add_comm y x] using hh)

/-- A numerical table only has to check the ordinary integer progressions on its surviving lines. -/
theorem captured_progression {n a b : ℕ} {S : Lines} (c : Captures n a b S) :
    ∃ x C : ℤ, (x,C)∈S ∧ (n:ℤ) ≡ G x [ZMOD (2:ℤ)^a*5^b] := by
  obtain ⟨x,y,H⟩:=exists_pair n a b
  have h : period a b = 2*((2:ℤ)^a*5^b) := by unfold period; rw [pow_succ]; ring
  rcases c x y H with hx|hy
  · exact ⟨x,_,hx,input_modEq (h ▸ H.xroot)⟩
  · exact ⟨y,_,hy,input_modEq (h ▸ H.yroot)⟩

end HeptagonalAnnulus.Joined

namespace HeptagonalAnnulus.Joined

open ArithmeticFunction PracticalComplements
open scoped ArithmeticFunction.sigma

/-- Exponent comparisons suffice when projecting a bank into the master period. -/
theorem period_dvd {a b A B : ℕ} (ha : a ≤ A) (hb : b ≤ B) : period a b ∣ period A B := by
  exact mul_dvd_mul (pow_dvd_pow (2:ℤ) (by omega : a+1 ≤ A+1)) (pow_dvd_pow (5:ℤ) hb)

theorem dilated_period {a b e f : ℕ} :
    2*((2^a*5^b*(2^e*5^f) : ℕ) : ℤ) = period (a+e) (b+f) := by
  unfold period
  push_cast
  rw [pow_succ, pow_add, pow_add]
  ring

/-- An inner radius obtained by rounding the square root upwards, with one extra unit. -/
theorem inner_coeff {hi r q cap : ℤ} (hr : 0 ≤ r)
    (bounds : (r=0 ∧ 5*hi^2 ≤ 2*q*cap) ∨
      (1 ≤ r ∧ 5*hi^2-2*q*cap ≤ 5*(r-1)^2)) :
    5*hi^2+3*r ≤ 5*r^2+2*q*cap := by
  rcases bounds with ⟨rfl,h⟩ | ⟨h,h'⟩ <;> nlinarith

/-- A normalized center is a multiple of twice its modulus, so dilation transports
the actual root and preserves its parity. Different centers give different indices. -/
theorem center_hit {n a b e f : ℕ} (he : 2 ≤ e) {P z center l hi r : ℤ}
    (root : P ∣ residual n z) (hr : 0 ≤ r)
    (s q cap : ℕ) (hs : s=2^a*5^b) (hq : q=2^e*5^f)
    (hc : cap=σ 1 q+1)
    (div : 2*((s*q:ℕ):ℤ) ∣ P) (hcenter : 2*(q:ℤ) ∣ center)
    (lo : 5*((s:ℤ)*l)^2 ≤ 2*(n:ℤ)) (up : 2*(n:ℤ) ≤ 5*((s:ℤ)*hi)^2)
    (coeff : 5*hi^2+3*r ≤ 5*r^2+2*(q:ℤ)*(cap:ℤ))
    (inner : (s:ℤ)*r ≤ |z-(s:ℤ)*center|) (outer : |z-(s:ℤ)*center| ≤ (s:ℤ)*(l-1)) :
    (z-(s:ℤ)*center)%2=z%2 ∧ witness n (z-(s:ℤ)*center) := by
  have hs0 : 0<s := by rw [hs]; positivity
  have hq0 : 0<q := by rw [hq]; positivity
  have hm := Nat.mul_pos hs0 hq0
  have hcon : z-(s:ℤ)*center ≡ z [ZMOD 2*((s*q:ℕ):ℤ)] := by
    obtain ⟨j,hj⟩ := hcenter
    exact Int.modEq_iff_dvd.2 ⟨j,by rw [hj]; push_cast; ring⟩
  refine ⟨(hcon.of_dvd (dvd_mul_right 2 _)).eq,?_⟩
  have hk := (residual_modEq n hcon).dvd_iff.2 (div.trans root)
  have hh := radial_bounds (s:=(s:ℤ)) (by exact_mod_cast hs0 : 1 ≤ (s:ℤ)) hr lo up
    coeff inner outer
  have hcap : s*cap ≤ σ 1 (s*q)+1 := by
    rw [hc,hs,hq]
    exact smooth_capacity he f a b
  have hcapI : (s:ℤ)*(cap:ℤ) ≤ ((σ 1 (s*q):ℕ):ℤ)+1 := by exact_mod_cast hcap
  have hp : practical (s*q) := by rw [hs,hq]; exact smooth_product_practical he f a b
  apply witness_of_capacity hm hp hk hh.1
  rw [Nat.cast_mul]
  exact hh.2.trans (mul_le_mul_of_nonneg_left hcapI (by positivity))

/-- Numeric interval depths are counts of *distinct centers*. A center can be
supplied by any modulus in the bank, without multiplying its contribution. -/
theorem bank_of_centers {n : ℕ} {P s : ℤ} (hs : 0<s) {zero one : ℤ→Prop}
    (cover : ℤ→Set ℤ)
    (sound : ∀ z c, 0 ≤ z → z<P → P∣residual n z → c∈cover z →
      (z-s*c)%2=z%2 ∧ witness n (z-s*c))
    (outside_zero : ∀ z, 0 ≤ z → z<P → ¬zero z → ∃ c, c∈cover z)
    (outside_one : ∀ z, 0 ≤ z → z<P → ¬one z →
      ∃ c d, c∈cover z ∧ d∈cover z ∧ c ≠ d) : BankSound n P zero one := by
  constructor
  · intro z h0 hP root h
    obtain ⟨c,hc⟩ := outside_zero z h0 hP h
    exact ⟨_,sound z c h0 hP root hc⟩
  · intro z h0 hP root h
    obtain ⟨c,d,hc,hd,hne⟩ := outside_one z h0 hP h
    apply two_of_indices _ (sound z c h0 hP root hc).2 (sound z d h0 hP root hd).2
    intro he
    exact hne (mul_left_cancel₀ hs.ne' (by omega : s*c=s*d))

end HeptagonalAnnulus.Joined

namespace HeptagonalAnnulus.Joined

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- A complete real phase interval remains valid after simultaneous arbitrary
two- and five-power dilation. The two output indices have opposite parities. -/
theorem smooth_band_sound {n l u A F a b : ℕ} (s : ℕ) (hs : s=2^a*5^b)
    (hl : 0<l) (cert : TailBand l u A F)
    (low : 5*(s*l)^2 ≤ 2*n) (high : 2*n ≤ 5*(s*u)^2) : TwoPractical n := by
  let P := period (a+A) (b+F)
  let Q := 2^A*5^F
  have sm : 0<s := by rw [hs]; positivity
  have sp : 0<(s:ℝ) := by exact_mod_cast sm
  have period_eq : P=2*(s:ℤ)*(Q:ℤ) := by
    dsimp [P,Q,period]
    rw [hs]
    push_cast
    simp only [pow_add,pow_one]
    ring
  have per_root (z : ℤ) (hlo : 0≤z) (hhi : z<P) (hr : P∣residual n z) :
      ∃ k : ℤ, k%2=z%2 ∧ witness n k := by
    let x : ℝ := (z:ℝ)/s
    have xl : 0≤x := div_nonneg (by exact_mod_cast hlo) sp.le
    have xu : x ≤ 2*(Q:ℝ) := by
      apply (div_le_iff₀ sp).2
      rw [period_eq] at hhi
      exact_mod_cast (by linarith only [hhi] : z ≤ 2*(Q:ℤ)*(s:ℤ))
    obtain ⟨e,f,r,j,he,hA,hF,coef,lower,upper⟩ := cert x xl xu
    let q := 2^e*5^f
    let k := z-(s:ℤ)*(2*(q:ℤ)*j)
    have line : (k:ℝ) = (s:ℝ)*(x-2*(q:ℝ)*(j:ℝ)) := by
      dsimp [k,x]
      push_cast
      field_simp
    have dist : ((|k|:ℤ):ℝ)=(s:ℝ)*|x-2*(q:ℝ)*(j:ℝ)| := by
      rw [Int.cast_abs,line,abs_mul,abs_of_pos sp]
    have inner := mul_le_mul_of_nonneg_left lower sp.le
    have outer := mul_le_mul_of_nonneg_left upper sp.le
    change _ ≤ (s:ℝ)*|x-2*(q:ℝ)*(j:ℝ)| at inner
    change (s:ℝ)*|x-2*(q:ℝ)*(j:ℝ)| ≤ _ at outer
    rw [←dist] at inner
    rw [←dist,Nat.cast_sub (by omega : 1≤l),Nat.cast_one] at outer
    have div : 2*((s*q:ℕ):ℤ) ∣ P := by
      rw [hs,show q=2^e*5^f from rfl,dilated_period]
      exact period_dvd (by omega) (by omega)
    have lowI : 5*((s:ℤ)*(l:ℤ))^2 ≤ 2*(n:ℤ) := by exact_mod_cast low
    have highI : 2*(n:ℤ) ≤ 5*((s:ℤ)*(u:ℤ))^2 := by exact_mod_cast high
    have coefI : 5*(u:ℤ)^2+3*(r:ℤ) ≤
        5*(r:ℤ)^2+2*(q:ℤ)*((smoothSigma e f+1:ℕ):ℤ) := by
      dsimp [q]
      exact_mod_cast coef
    have innerI : (s:ℤ)*(r:ℤ) ≤ |k| := by exact_mod_cast inner
    have outerCast : ((|k|:ℤ):ℝ) ≤ (((s:ℤ)*((l:ℤ)-1):ℤ):ℝ) := by
      push_cast
      simpa only [Int.cast_abs] using outer
    have outerI : |k| ≤ (s:ℤ)*((l:ℤ)-1) := by exact_mod_cast outerCast
    refine ⟨k,center_hit (l:=(l:ℤ)) (hi:=(u:ℤ)) (center:=2*(q:ℤ)*j) he hr
      (by positivity : 0≤(r:ℤ)) s q (smoothSigma e f+1)
      hs rfl (by simp [q,smoothSigma_eq]) div (dvd_mul_right _ _)
      lowI highI coefI innerI outerI⟩
  obtain ⟨x,y,H⟩ := exists_pair n (a+A) (b+F)
  obtain ⟨j,hj,goodj⟩ := per_root x H.xlo H.xhi H.xroot
  obtain ⟨k,hk,goodk⟩ := per_root y H.ylo H.yhi H.yroot
  exact two_of_indices (by rintro rfl; exact H.parity (hj.symm.trans hk)) goodj goodk

end HeptagonalAnnulus.Joined

namespace HeptagonalAnnulus

open ArithmeticFunction PracticalComplements PracticalPentagonal
open scoped ArithmeticFunction.sigma

private theorem residual_congr {w x y : ℤ} (n : ℕ) (h : x ≡ y [ZMOD w]) :
    residual n x ≡ residual n y [ZMOD w] :=
  Int.ModEq.rfl.sub (h.mul ((h.mul_left 5).sub Int.ModEq.rfl))

/-- Pick a root of the desired parity in a single positive master period. -/
private theorem master_phase (n a b : ℕ) (E : Fin 2) {m : ℕ} (hm : m=2^a*5^b) :
    ∃ z : ℤ, 0 ≤ z ∧ z < 2*(m:ℤ) ∧ z%2=E.val ∧ 2*(m:ℤ) ∣ residual n z := by
  have hm0 : 0 < (m:ℤ) := by rw [hm]; positivity
  let W := 2*(m:ℤ)
  obtain ⟨y,hy,_,_,hd⟩ := centered_roots n a b m hm E
  have hsub : W ∣ 2*((2*m:ℕ):ℤ) := by
    have hw : ((2*m:ℕ):ℤ)=W := by simp [W]
    rw [hw]
    exact dvd_mul_left W 2
  have hmod := Int.mod_modEq y W
  have parity : y%W ≡ y [ZMOD 2] := hmod.of_dvd (dvd_mul_right 2 (m:ℤ))
  exact ⟨y%W,Int.emod_nonneg _ (by dsimp [W]; positivity),
    Int.emod_lt_of_pos _ (by positivity),parity.eq.trans hy,
    (residual_congr n hmod).dvd_iff.2 (hsub.trans hd)⟩

private theorem band_one {lo hi A F h n : ℕ} (hlo : 0 < lo) (hband : TailBand lo hi A F)
    (low : 5*(2^h*lo)^2 ≤ 2*n) (high : 2*n ≤ 5*(2^h*hi)^2) (E : Fin 2) :
    ∃ k : ℤ, k%2=E.val ∧ witness n k := by
  let s : ℕ := 2^h
  let Q : ℕ := 2^A*5^F
  have hs : 0 < s := by dsimp [s]; positivity
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have hsI : (1:ℤ) ≤ s := by exact_mod_cast hs
  have big : s*Q=2^(h+A)*5^F := by dsimp [s,Q]; rw [pow_add]; ring
  obtain ⟨z,hz,hz',he,hd⟩ := master_phase n (h+A) F E big
  let x : ℝ := (z:ℝ)/s
  have hx : 0 ≤ x := div_nonneg (by exact_mod_cast hz) hsR.le
  have hx' : x ≤ 2*(Q:ℝ) := by
    apply (div_le_iff₀ hsR).2
    have hh : (z:ℝ) < 2*(s*Q:ℕ) := by exact_mod_cast hz'
    push_cast at hh
    linarith only [hh]
  obtain ⟨a,b,r,j,ha,ha',hb,coef,lower,upper⟩ := hband x hx hx'
  let q : ℕ := 2^a*5^b
  have hq : 0 < q := by dsimp [q]; positivity
  let m : ℕ := s*q
  have hm : 0 < m := Nat.mul_pos hs hq
  have hqq : q ∣ Q := Nat.mul_dvd_mul (pow_dvd_pow 2 ha') (pow_dvd_pow 5 hb)
  have hdv : 2*(m:ℤ) ∣ 2*((s*Q:ℕ):ℤ) := by
    exact_mod_cast Nat.mul_dvd_mul_left 2 (Nat.mul_dvd_mul_left s hqq)
  let k : ℤ := z-2*(m:ℤ)*j
  have hc : k ≡ z [ZMOD 2*(m:ℤ)] := Int.modEq_iff_dvd.2 ⟨j,by dsimp [k]; ring⟩
  have hk : 2*(m:ℤ) ∣ residual n k := (residual_congr n hc).dvd_iff.2 (hdv.trans hd)
  have parity : k ≡ z [ZMOD 2] := hc.of_dvd (dvd_mul_right 2 (m:ℤ))
  refine ⟨k,parity.eq.trans he,?_⟩
  have rel : (k:ℝ)=(s:ℝ)*(x-2*(q:ℝ)*(j:ℝ)) := by
    dsimp [k,x,m]
    push_cast
    field_simp
  have ab : ((|k|:ℤ):ℝ)=(s:ℝ)*|x-2*(q:ℝ)*(j:ℝ)| := by
    rw [Int.cast_abs,rel,abs_mul,abs_of_pos hsR]
  have ablo : (s:ℤ)*r ≤ |k| := by
    have hhh := mul_le_mul_of_nonneg_left lower hsR.le
    change (s:ℝ)*r ≤ (s:ℝ)*|x-2*(q:ℝ)*(j:ℝ)| at hhh
    rw [←ab] at hhh
    exact_mod_cast hhh
  have abhi : |k| ≤ (s:ℤ)*((lo:ℤ)-1) := by
    have hhh := mul_le_mul_of_nonneg_left upper hsR.le
    change (s:ℝ)*|x-2*(q:ℝ)*(j:ℝ)| ≤ (s:ℝ)*((lo-1:ℕ):ℝ) at hhh
    rw [←ab,Nat.cast_sub (by omega : 1 ≤ lo),Nat.cast_one] at hhh
    exact_mod_cast hhh
  let cap := smoothSigma a b+1
  have hh := radial_bounds (n:=n) (s:=(s:ℤ)) (l:=(lo:ℤ)) (h:=(hi:ℤ)) (r:=(r:ℤ))
    (q:=(q:ℤ)) (cap:=(cap:ℤ)) hsI (by positivity) (by exact_mod_cast low)
    (by exact_mod_cast high) (by exact_mod_cast coef) ablo abhi
  have hcap : s*cap ≤ σ 1 m+1 := by
    dsimp [cap]
    rw [smoothSigma_eq]
    exact dyadic_capacity h hq
  have hicap : (s:ℤ)*(cap:ℤ) ≤ ((σ 1 m:ℕ):ℤ)+1 := by exact_mod_cast hcap
  have hm' : m=2^(h+a)*5^b := by dsimp [m,q,s]; rw [pow_add]; ring
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ h+a)
  have pm : practical m := hm' ▸ practical_base (h+a) b 5 (by decide) (by omega)
  apply witness_of_capacity hm pm hk hh.1
  have hz1 : (m:ℤ)=(s:ℤ)*q := by simp [m]
  have hmid : residual n k ≤ 2*(m:ℤ)*((s:ℤ)*(cap:ℤ)) := by
    simpa only [←hz1] using hh.2
  exact hmid.trans (mul_le_mul_of_nonneg_left hicap (by positivity : 0 ≤ 2*(m:ℤ)))

/-- A complete phase certificate for one seed band works for every dyadic dilation. -/
theorem tail_band_sound {lo hi A F h n : ℕ} (hlo : 0 < lo) (hband : TailBand lo hi A F)
    (low : 5*(2^h*lo)^2 ≤ 2*n) (high : 2*n ≤ 5*(2^h*hi)^2) : TwoPractical n := by
  obtain ⟨x,hx,t,ht,pt,ex⟩ := band_one hlo hband low high 0
  obtain ⟨y,hy,u,hu,pu,ey⟩ := band_one hlo hband low high 1
  have hxy : x≠y := by rintro rfl; omega
  refine ⟨x,y,t,u,hxy,?_,ht,hu,pt,pu,ex,ey⟩
  rintro rfl
  exact hxy (G_injective (by omega))

end HeptagonalAnnulus

namespace HeptagonalAnnulus

/-- Every integer unit interval of the indicated radial range lies in one verified seed band. -/
def SeedCover (L H : ℕ) : Prop :=
  ∀ i : ℕ, L ≤ i → i < H →
    ∃ lo hi A F : ℕ, 0 < lo ∧ lo ≤ i ∧ i < hi ∧ TailBand lo hi A F

theorem SeedCover.of_band {lo hi A F : ℕ} (hp : 0 < lo) (H : TailBand lo hi A F) :
    SeedCover lo hi := fun _ hl hh => ⟨lo,hi,A,F,hp,hl,hh,H⟩

theorem SeedCover.join {a b c : ℕ} (left : SeedCover a b) (right : SeedCover b c) :
    SeedCover a c := by
  intro i h1 h2
  by_cases h : i < b
  · exact left i h1 h
  · exact right i (by omega) h2

/-- The integer square root selects the correct seed and scale without rounding a real endpoint. -/
theorem octave_to_tail {B n : ℕ} (hB : 0 < B) (H : SeedCover B (2*B))
    (hn : 5*B^2 ≤ 2*n) : TwoPractical n := by
  let R := Nat.sqrt (2*n/5)
  have hBR : B ≤ R := Nat.le_sqrt'.2 ((Nat.le_div_iff_mul_le (by decide : 0 < 5)).2
    (by simpa only [Nat.mul_comm _ 5] using hn))
  have hx : 1 ≤ R/B := (Nat.le_div_iff_mul_le hB).2 (by simpa using hBR)
  obtain ⟨h,hl,hu⟩ := exists_nat_pow_near hx (by decide : (1:ℕ) < 2)
  let s : ℕ := 2^h
  have hs : 0 < s := by dsimp [s]; positivity
  have hlow : B ≤ R/s := (Nat.le_div_iff_mul_le hs).2 (by
    simpa only [Nat.mul_comm B s] using (Nat.le_div_iff_mul_le hB).1 hl)
  have hhi : R/s < 2*B := (Nat.div_lt_iff_lt_mul hs).2 (by
    have hh := (Nat.div_lt_iff_lt_mul hB).1 hu
    dsimp [s]
    simpa only [pow_succ, Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh)
  obtain ⟨lo,hi,A,F,hlo,hli,hiu,hband⟩ := H (R/s) hlow hhi
  have hsl : s*lo ≤ R := by
    simpa only [Nat.mul_comm lo s] using (Nat.le_div_iff_mul_le hs).1 hli
  have hsh : R < s*hi := by
    simpa only [Nat.mul_comm hi s] using (Nat.div_lt_iff_lt_mul hs).1 hiu
  have ls := (Nat.le_div_iff_mul_le (by decide : 0 < 5)).1 (Nat.le_sqrt'.1 hsl)
  have us := (Nat.div_lt_iff_lt_mul (by decide : 0 < 5)).1 (Nat.sqrt_lt'.1 hsh)
  exact tail_band_sound (h:=h) hlo hband (by simpa only [Nat.mul_comm _ 5] using ls)
    (by simpa only [Nat.mul_comm _ 5] using us.le)

theorem ten_pow_23 {n : ℕ} (bands : SeedCover 200000000000 400000000000)
    (hn : 10^23 ≤ n) : TwoPractical n :=
  octave_to_tail (B:=200000000000) (by decide) bands (by omega)

end HeptagonalAnnulus

namespace HeptagonalAnnulus

open OMA.S_oeis_a336431

/-- The signed generalized heptagonal number dominates the absolute index. -/
theorem abs_le_heptagonal (k : ℤ) : |k| ≤ G k := by
  unfold G
  apply (Int.le_ediv_iff_mul_le (by decide : (0:ℤ) < 2)).2
  by_cases h : 0 ≤ k
  · rw [abs_of_nonneg h]
    rcases h.eq_or_lt with rfl | hp
    · norm_num
    · nlinarith [mul_nonneg h (by omega : 0 ≤ k-1)]
  · rw [abs_of_neg (by omega : k < 0)]
    nlinarith [sq_nonneg k]

theorem heptagonalIndices_finite (n : ℕ) : (heptagonalIndices n).Finite := by
  apply (Set.finite_Icc (-(n:ℤ)) (n:ℤ)).subset
  rintro k ⟨t,ht,he⟩
  change (n:ℤ) = (t:ℤ) + G k at he
  apply abs_le.mp
  exact (abs_le_heptagonal k).trans (by omega)

theorem two_le_ncard {n : ℕ} (h : TwoPractical n) :
    2 ≤ (heptagonalIndices n).ncard := by
  obtain ⟨x,y,t,u,hxy,_,ht,hu,pt,pu,ex,ey⟩ := h
  exact (Set.one_lt_ncard (heptagonalIndices_finite n)).2
    ⟨x,⟨t,⟨ht,pt⟩,ex⟩,y,⟨u,⟨hu,pu⟩,ey⟩,hxy⟩

theorem large_c1_count {n : ℕ} (bands : SeedCover 200000000000 400000000000)
    (hn : 10^23 ≤ n) : 2 ≤ (heptagonalIndices n).ncard :=
  two_le_ncard (ten_pow_23 bands hn)

end HeptagonalAnnulus


namespace HeptagonalAnnulus.JoinedSeeds
private def good (r : ℕ × ℕ) : Prop := 0 < r.1 ∧ ∃ A F, TailBand r.1 r.2 A F
private theorem consGood {r : ℕ × ℕ} {rs : List (ℕ × ℕ)}
    (this : good r) (rest : ∀ w ∈ rs, good w) : ∀ w ∈ r :: rs, good w := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | h
  · exact this
  · exact rest w h
private theorem nilGood : ∀ w ∈ ([] : List (ℕ × ℕ)), good w := by simp
private theorem good00 : good (60620,60826) :=
  ⟨by decide,16,3,fun x _ _ => large00 x⟩
private theorem good01 : good (60800,61031) :=
  ⟨by decide,16,3,fun x _ _ => large01 x⟩
private theorem good02 : good (61000,61200) :=
  ⟨by decide,16,3,fun x _ _ => large02 x⟩
private theorem good03 : good (61200,61447) :=
  ⟨by decide,16,3,fun x _ _ => large03 x⟩
private theorem good04 : good (61446,61657) :=
  ⟨by decide,16,3,fun x _ _ => large04 x⟩
private theorem good05 : good (61600,61800) :=
  ⟨by decide,16,3,fun x _ _ => large05 x⟩
private theorem good06 : good (75571,77250) :=
  ⟨by decide,14,4,fun x _ _ => large06 x⟩
private theorem good07 : good (77148,78250) :=
  ⟨by decide,14,4,fun x _ _ => large07 x⟩
private theorem good08 : good (78125,78750) :=
  ⟨by decide,14,4,fun x _ _ => large08 x⟩
private theorem good09 : good (78613,79101) :=
  ⟨by decide,14,4,fun x _ _ => large09 x⟩
private theorem good10 : good (79000,79250) :=
  ⟨by decide,14,4,fun x _ _ => large10 x⟩
private theorem good11 : good (79167,79430) :=
  ⟨by decide,14,4,fun x _ _ => large11 x⟩
private theorem good12 : good (80076,80640) :=
  ⟨by decide,14,4,fun x _ _ => large12 x⟩
private theorem good13 : good (80500,80810) :=
  ⟨by decide,14,4,fun x _ _ => large13 x⟩
private theorem good14 : good (94482,96191) :=
  ⟨by decide,12,5,fun x _ _ => large14 x⟩
private theorem good15 : good (96191,97167) :=
  ⟨by decide,12,5,fun x _ _ => large15 x⟩
private theorem good16 : good (97167,98144) :=
  ⟨by decide,12,5,fun x _ _ => large16 x⟩
private theorem good17 : good (98144,98632) :=
  ⟨by decide,12,5,fun x _ _ => large17 x⟩
private theorem good18 : good (98632,98876) :=
  ⟨by decide,12,5,fun x _ _ => large18 x⟩
private theorem good19 : good (98876,99120) :=
  ⟨by decide,12,5,fun x _ _ => large19 x⟩
private theorem good20 : good (100097,100341) :=
  ⟨by decide,12,5,fun x _ _ => large20 x⟩
private theorem good21 : good (102498,102761) :=
  ⟨by decide,12,2,fun x _ _ => large21 x⟩
private theorem good22 : good (102538,103026) :=
  ⟨by decide,12,5,fun x _ _ => large22 x⟩
private theorem good23 : good (103026,103270) :=
  ⟨by decide,12,5,fun x _ _ => large23 x⟩
private theorem good24 : good (118163,121093) :=
  ⟨by decide,17,6,fun x _ _ => large24 x⟩
private theorem good25 : good (120913,121280) :=
  ⟨by decide,17,3,fun x _ _ => large25 x⟩
private theorem good26 : good (121467,122069) :=
  ⟨by decide,17,3,fun x _ _ => large26 x⟩
private theorem good27 : good (122240,122560) :=
  ⟨by decide,17,3,fun x _ _ => large27 x⟩
private theorem good28 : good (122557,123046) :=
  ⟨by decide,17,3,fun x _ _ => large28 x⟩
private theorem good29 : good (123480,123816) :=
  ⟨by decide,17,3,fun x _ _ => large29 x⟩
private theorem good30 : good (123748,124018) :=
  ⟨by decide,17,3,fun x _ _ => large30 x⟩
private theorem good31 : good (123994,124257) :=
  ⟨by decide,17,3,fun x _ _ => large31 x⟩
private theorem good32 : good (124250,124500) :=
  ⟨by decide,17,3,fun x _ _ => large32 x⟩
private theorem good33 : good (124500,124750) :=
  ⟨by decide,17,3,fun x _ _ => large33 x⟩
private theorem good34 : good (124750,125000) :=
  ⟨by decide,17,3,fun x _ _ => large34 x⟩
private theorem good35 : good (128295,129119) :=
  ⟨by decide,11,6,fun x _ _ => large35 x⟩
private theorem good36 : good (129119,129531) :=
  ⟨by decide,11,6,fun x _ _ => large36 x⟩
private theorem good37 : good (151060,151389) :=
  ⟨by decide,15,4,fun x _ _ => large37 x⟩
private theorem good38 : good (158690,159056) :=
  ⟨by decide,15,4,fun x _ _ => large38 x⟩
private theorem good39 : good (198240,198728) :=
  ⟨by decide,13,5,fun x _ _ => large39 x⟩
private theorem good40 : good (200682,201505) :=
  ⟨by decide,13,5,fun x _ _ => large40 x⟩
private theorem good41 : good (209332,209797) :=
  ⟨by decide,14,5,fun x _ _ => large41 x⟩
private theorem good42 : good (318112,318662) :=
  ⟨by decide,16,4,fun x _ _ => large42 x⟩
private theorem good43 : good (397456,398189) :=
  ⟨by decide,14,5,fun x _ _ => large43 x⟩
private theorem good44 : good (416570,417966) :=
  ⟨by decide,15,6,fun x _ _ => large44 x⟩
private theorem good45 : good (500000,500485) :=
  ⟨by decide,19,3,fun x _ _ => large45 x⟩
private theorem good46 : good (654417,662870) :=
  ⟨by decide,18,7,fun x _ _ => large46 x⟩
private theorem good47 : good (662870,664561) :=
  ⟨by decide,18,7,fun x _ _ => large47 x⟩
private theorem good48 : good (796378,797477) :=
  ⟨by decide,15,5,fun x _ _ => large48 x⟩
private theorem good49 : good (3238275,3242501) :=
  ⟨by decide,17,8,fun x _ _ => large49 x⟩
private theorem good50 : good (3322805,3349312) :=
  ⟨by decide,18,8,fun x _ _ => large50 x⟩
private theorem good51 : good (3521802,3541608) :=
  ⟨by decide,22,8,fun x _ _ => large51 x⟩
private theorem good52 : good (3541608,3568016) :=
  ⟨by decide,22,8,fun x _ _ => large52 x⟩
private theorem good53 : good (3568016,3581220) :=
  ⟨by decide,22,8,fun x _ _ => large53 x⟩
private theorem good54 : good (22369646,22406436) :=
  ⟨by decide,20,9,fun x _ _ => large54 x⟩
private theorem good55 : good (71624400,71763617) :=
  ⟨by decide,24,8,fun x _ _ => large55 x⟩
private theorem good56 : good (73712657,73851875) :=
  ⟨by decide,24,10,fun x _ _ => large56 x⟩
private theorem good57 : good (112032180,112697664) :=
  ⟨by decide,27,10,fun x _ _ => large57 x⟩
private theorem good58 : good (408308224,408659424) :=
  ⟨by decide,24,5,fun x _ _ => large58 x⟩
private theorem good59 : good (817318848,817670049) :=
  ⟨by decide,25,5,fun x _ _ => large59 x⟩
private theorem good60 : good (817670049,818021250) :=
  ⟨by decide,25,5,fun x _ _ => large60 x⟩
private theorem good61 : good (916792320,920295780) :=
  ⟨by decide,30,12,fun x _ _ => large61 x⟩
private theorem good62 : good (1306143750,1307234375) :=
  ⟨by decide,28,4,fun x _ _ => large62 x⟩
private theorem good63 : good (1840591560,1842816425) :=
  ⟨by decide,31,12,fun x _ _ => large63 x⟩
private theorem good64 : good (2614468750,2615559375) :=
  ⟨by decide,29,4,fun x _ _ => large64 x⟩
private theorem good65 : good (5231118750,5232209375) :=
  ⟨by decide,30,4,fun x _ _ => large65 x⟩
private theorem good66 : good (5232209375,5233300000) :=
  ⟨by decide,30,4,fun x _ _ => large66 x⟩
private theorem good67 : good (54997024768,55028156250) :=
  ⟨by decide,32,5,fun x _ _ => large67 x⟩

set_option maxRecDepth 65536 in
theorem smoothBands : ∀ w ∈ ([(60620,60826),(60800,61031),(61000,61200),(61200,61447),(61446,61657),(61600,61800),(75571,77250),(77148,78250),(78125,78750),(78613,79101),(79000,79250),(79167,79430),(80076,80640),(80500,80810),(94482,96191),(96191,97167),(97167,98144),(98144,98632),(98632,98876),(98876,99120),(100097,100341),(102498,102761),(102538,103026),(103026,103270),(118163,121093),(120913,121280),(121467,122069),(122240,122560),(122557,123046),(123480,123816),(123748,124018),(123994,124257),(124250,124500),(124500,124750),(124750,125000),(128295,129119),(129119,129531),(151060,151389),(158690,159056),(198240,198728),(200682,201505),(209332,209797),(318112,318662),(397456,398189),(416570,417966),(500000,500485),(654417,662870),(662870,664561),(796378,797477),(3238275,3242501),(3322805,3349312),(3521802,3541608),(3541608,3568016),(3568016,3581220),(22369646,22406436),(71624400,71763617),(73712657,73851875),(112032180,112697664),(408308224,408659424),(817318848,817670049),(817670049,818021250),(916792320,920295780),(1306143750,1307234375),(1840591560,1842816425),(2614468750,2615559375),(5231118750,5232209375),(5232209375,5233300000),(54997024768,55028156250)] : List (ℕ × ℕ)), good w :=
  (consGood good00 (consGood good01 (consGood good02 (consGood good03 (consGood good04 (consGood good05 (consGood good06 (consGood good07 (consGood good08 (consGood good09 (consGood good10 (consGood good11 (consGood good12 (consGood good13 (consGood good14 (consGood good15 (consGood good16 (consGood good17 (consGood good18 (consGood good19 (consGood good20 (consGood good21 (consGood good22 (consGood good23 (consGood good24 (consGood good25 (consGood good26 (consGood good27 (consGood good28 (consGood good29 (consGood good30 (consGood good31 (consGood good32 (consGood good33 (consGood good34 (consGood good35 (consGood good36 (consGood good37 (consGood good38 (consGood good39 (consGood good40 (consGood good41 (consGood good42 (consGood good43 (consGood good44 (consGood good45 (consGood good46 (consGood good47 (consGood good48 (consGood good49 (consGood good50 (consGood good51 (consGood good52 (consGood good53 (consGood good54 (consGood good55 (consGood good56 (consGood good57 (consGood good58 (consGood good59 (consGood good60 (consGood good61 (consGood good62 (consGood good63 (consGood good64 (consGood good65 (consGood good66 (consGood good67 nilGood))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end HeptagonalAnnulus.JoinedSeeds

theorem OMA.solution : OMA.R_oeis_a336431_R1_H1_R1_H3_R1.H1 := by
  intro n a b r hr hl hu
  obtain ⟨pos,A,F,band⟩ := HeptagonalAnnulus.JoinedSeeds.smoothBands r hr
  apply HeptagonalAnnulus.two_le_ncard
  exact HeptagonalAnnulus.Joined.smooth_band_sound (2^a*5^b) rfl pos band hl hu
