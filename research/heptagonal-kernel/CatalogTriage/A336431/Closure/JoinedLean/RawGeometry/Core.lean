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
#print axioms HeptagonalRawGeometry.append_band
