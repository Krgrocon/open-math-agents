import Init
import Init.Data.Nat.Sqrt.Basic

namespace HeptagonalRawGeometry

structure Side where
  step : Int
  left : Int
  right : Int
  deriving DecidableEq, Inhabited

structure Row where
  e : Nat
  f : Nat
  inner : Nat
  negative : Bool

def Row.q (r : Row) := 2^r.e * 5^r.f

def Row.side (l : Nat) (r : Row) : Side :=
  let w := (l:Int)-1
  let v := (r.inner:Int)
  let d := 2*(r.q:Int)
  if r.inner=0 then ⟨d,-w,w⟩ else if r.negative then ⟨d,-w,-v⟩ else ⟨d,v,w⟩

def Row.valid (l u : Nat) (r : Row) : Bool :=
  let sigma := (2^(r.e+1)-1)*((5^(r.f+1)-1)/4)
  decide (2 ≤ r.e ∧ r.e ≤ 18 ∧ r.f ≤ 4 ∧ r.inner+1 ≤ l ∧
    5*u^2+3*r.inner ≤ 5*r.inner^2+2*r.q*(sigma+1))

structure Span where
  center : Int
  left : Int
  right : Int

def pick (ss : Array Side) (x : Int) (code : Nat) : Span :=
  let row := ss[code/2]?.getD default
  let c := row.step*((x-row.left)/row.step-(code%2:Nat))
  ⟨c,c+row.left,c+row.right⟩

def walk (two : Bool) (ss : Array Side) : List (Nat × Nat) → Int → Int → Bool
  | [], x, stop => decide (stop≤x)
  | (u,v)::tail, x, stop =>
    let a := pick ss x u
    let b := pick ss x v
    let e := min stop (if two then min a.right b.right else a.right)
    (decide (u/2 < ss.size) && decide (a.left≤x ∧ x<e) &&
      (!two || (decide (v/2 < ss.size) && decide (b.left≤x ∧ a.center≠b.center)))) &&
      walk two ss tail e stop

inductive Piece where
  | hole (stop : Int)
  | covered (stop : Int) (codes : List (Nat × Nat))

def band (two : Bool) (ss : Array Side) (stop : Int) : Int → List Piece → Bool
  | x, [] => decide (stop≤x)
  | _, .hole r::xs => band two ss stop r xs
  | x, .covered r codes::xs => walk two ss codes x r && band two ss stop r xs

def afterPieces (x : Int) : List Piece → Int
  | [] => x
  | .hole u::tail | .covered u _::tail => afterPieces u tail

theorem append_band {two : Bool} {ss : Array Side} {l m u : Int} {xs ys : List Piece}
    (endpt : afterPieces l xs=m) (left : band two ss m l xs=true)
    (right : band two ss u m ys=true) : band two ss u l (xs++ys)=true := by
  induction xs generalizing l with
  | nil =>
    change l=m at endpt
    simpa only [List.nil_append,endpt] using right
  | cons x xs ih =>
    cases x with
    | hole v => exact ih endpt left
    | covered v cs =>
      change (_ && _) = true at left ⊢
      exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp left).1,ih endpt (Bool.and_eq_true_iff.mp left).2⟩

def holes (x : Int) : List Piece → List (Int × Int)
  | [] => []
  | .hole u::tail => (x,u)::holes u tail
  | .covered u _::tail => holes u tail

def octets : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,h => h%256 :: octets n (h/256)

def pairs : List Nat → List (Nat × Nat)
  | a::b::rest => (a,b)::pairs rest
  | _ => []

def unpack (two : Bool) (words : List (Nat × Nat)) :=
  let bytes := words.flatMap fun h => octets h.1 h.2
  if two then pairs bytes else bytes.map fun i => (i,0)

structure Certificate where
  lo : Nat
  hi : Nat
  rows : Array Row
  sides : Array Side
  once : List Piece
  twice : List Piece
  zeros : List (Int × Int)
  ones : List (Int × Int)

def Certificate.Valid (c : Certificate) : Prop :=
  c.rows.all (Row.valid c.lo c.hi) = true ∧ c.sides=c.rows.map (Row.side c.lo) ∧
  band false c.sides 327680000 0 c.once=true ∧ band true c.sides 327680000 0 c.twice=true ∧
  holes 0 c.once=c.zeros ∧ holes 0 c.twice=c.ones

end HeptagonalRawGeometry


namespace HeptagonalRawGeometry.Constructed

structure Proposal where
  stop : Int
  codes : Option (Nat × Nat)

def addHole (stop : Int) : List Piece → List Piece
  | .hole next :: rest => .hole next :: rest
  | rest => .hole stop :: rest

private theorem addHole_ok {two : Bool} {ss : Array Side} {start stop last : Int} {rest : List Piece}
    (h : band two ss last stop rest = true) : band two ss last start (addHole stop rest) = true := by
  cases rest with
  | nil => exact h
  | cons head tail => cases head <;> exact h

/-- The first interval not supported by a proposed pair is recorded as a gap.
Exhausting the step budget also leaves a gap covering the remaining range. -/
def trace (two : Bool) (ss : Array Side) (last : Int) (next : Int → Proposal) :
    Nat → Int → List Piece
  | 0, x => if last ≤ x then [] else [.hole last]
  | k+1, x =>
    if last ≤ x then [] else
      let p := next x
      let u := min last (max (x+1) p.stop)
      let rest := trace two ss last next k u
      match p.codes with
      | none => addHole u rest
      | some c => if walk two ss [c] x u then .covered u [c] :: rest else addHole u rest

theorem trace_ok (two : Bool) (ss : Array Side) (last : Int) (next : Int → Proposal)
    (fuel : Nat) (x : Int) : band two ss last x (trace two ss last next fuel x) = true := by
  induction fuel generalizing x with
  | zero => by_cases done : last ≤ x <;> simp [trace,done,band]
  | succ k ih =>
    by_cases done : last ≤ x
    · simp [trace,done,band]
    simp only [trace, if_neg done]
    let u := min last (max (x+1) (next x).stop)
    have rest := ih u
    cases code : (next x).codes with
    | none => exact addHole_ok rest
    | some c =>
      by_cases pass : walk two ss [c] x u = true
      · change band two ss last x
          (if walk two ss [c] x u then .covered u [c] :: _ else _) = true
        rw [if_pos pass]
        exact Bool.and_eq_true_iff.mpr ⟨pass, rest⟩
      · change band two ss last x
          (if walk two ss [c] x u then .covered u [c] :: _ else _) = true
        rw [if_neg pass]
        exact addHole_ok rest

/-- The suggested rows and choices may be computed by any search. Filtering rows and
checking each proposed span ensures that the output is a valid certificate. -/
def certificate (lo hi : Nat) (proposed : List Row) (fuel : Nat)
    (suggest : Bool → Array Side → Int → Proposal) : Certificate :=
  let rows := (proposed.filter (Row.valid lo hi)).toArray
  let ss := rows.map (Row.side lo)
  let one := trace false ss 327680000 (suggest false ss) fuel 0
  let two := trace true ss 327680000 (suggest true ss) fuel 0
  ⟨lo,hi,rows,ss,one,two,holes 0 one,holes 0 two⟩

theorem certificate_valid (lo hi : Nat) (proposed : List Row) (fuel : Nat)
    (suggest : Bool → Array Side → Int → Proposal) : (certificate lo hi proposed fuel suggest).Valid := by
  refine ⟨?_,rfl,trace_ok ..,trace_ok ..,rfl,rfl⟩
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro r hr
  change r ∈ (proposed.filter (Row.valid lo hi)).toArray at hr
  change Row.valid lo hi r = true
  have selected : r ∈ proposed.filter (Row.valid lo hi) := by simpa using hr
  exact (List.mem_filter.mp selected).2

end HeptagonalRawGeometry.Constructed



namespace HeptagonalRawGeometry.Constructed

def proposedRows (lo hi : Nat) : List Row :=
  (List.range 14).flatMap fun j => (List.range 5).flatMap fun f =>
    let e := j+5
    let q := 2^e * 5^f
    let cap := (2^(e+1)-1) * ((5^(f+1)-1)/4) + 1
    let delta := 5*hi^2 - 2*q*cap
    let inner := if delta=0 then 0 else ((delta-1)/5).sqrt+2
    if inner+1 > lo then [] else if inner=0 then [⟨e,f,0,false⟩]
    else [⟨e,f,inner,true⟩,⟨e,f,inner,false⟩]

structure Candidate where
  center : Int
  edge : Int
  code : Nat

structure Choices where
  first : Option Candidate
  second : Option Candidate
  nextStart : Int

def Choices.offer (s : Choices) (c : Candidate) : Choices :=
  match s.first with
  | none => {s with first := some c}
  | some a =>
    if c.center=a.center then
      if a.edge<c.edge then {s with first := some c} else s
    else if a.edge<c.edge then {s with first := some c, second := some a}
    else match s.second with
      | none => {s with second := some c}
      | some b => if b.edge<c.edge then {s with second := some c} else s

def Choices.select (s : Choices) (x center edge : Int) (code : Nat) : Choices :=
  if x<edge then s.offer ⟨center,edge,code⟩ else s

def examine (two : Bool) (ss : Array Side) (x : Int) (s : Choices) (i : Nat) : Choices :=
  let row := ss[i]?.getD default
  let center := row.step*((x-row.left)/row.step)
  let next := min s.nextStart (center+row.step+row.left)
  let a := ({s with nextStart := next} : Choices).select x center (center+row.right) (2*i)
  if two then a.select x (center-row.step) (center-row.step+row.right) (2*i+1) else a

def greedy (two : Bool) (ss : Array Side) (x : Int) : Proposal :=
  let choices := (List.range ss.size).foldl (examine two ss x) ⟨none,none,327680000⟩
  match choices.first, (if two then choices.second else choices.first) with
  | some a, some b => ⟨b.edge,some (a.code,b.code)⟩
  | _, _ => ⟨choices.nextStart,none⟩

def generated (lo hi : Nat) : Certificate :=
  certificate lo hi (proposedRows lo hi) 13000 greedy

theorem generated_valid (lo hi : Nat) : (generated lo hi).Valid :=
  certificate_valid lo hi _ _ _

end HeptagonalRawGeometry.Constructed



open HeptagonalRawGeometry.Constructed

private def showArcs (xs : List (Int × Int)) : String :=
  String.intercalate "," (xs.map fun (l,u) => toString l ++ "/" ++ toString u)

def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "expected a two-column file")
  let output ← IO.getStdout
  let contents ← IO.FS.readFile input
  for line in contents.splitOn "\n" do
    if !line.isEmpty then
      let [low,high] := line.trimAscii.toString.splitOn " " | throw (IO.userError "malformed row")
      let some l := low.toNat? | throw (IO.userError "malformed low endpoint")
      let some u := high.toNat? | throw (IO.userError "malformed high endpoint")
      let c := generated l u
      output.putStrLn (low ++ " " ++ high ++ " " ++ showArcs c.zeros ++ " " ++ showArcs c.ones)
      output.flush
