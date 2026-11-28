import CatalogTriage.A336431.Closure.JoinedLean.RawGeometry.Core

namespace HeptagonalRawGeometry

def fields (radix : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,w => w%radix :: fields radix n (w/radix)

def unroll (radix : Nat) (words : List (Nat × Nat)) :=
  words.flatMap fun w => fields radix w.1 w.2

def decode (two : Bool) : List Nat → List Nat → List Piece
  | [],_ => []
  | h::headers,bytes =>
    let stop := h%4294967296
    let count := h/4294967296
    if count=0 then .hole stop :: decode two headers bytes else
      let size := if two then 2*count else count
      let b := bytes.take size
      let codes := if two then pairs b else b.map fun i => (i,0)
      .covered stop codes :: decode two headers (bytes.drop size)

def packed (two : Bool) (headers data : List (Nat × Nat)) :=
  decode two (unroll (2^64) headers) (unroll 256 data)

theorem holes_append (xs ys : List Piece) (l : Int) :
    holes l (xs++ys)=holes l xs ++ holes (afterPieces l xs) ys := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | hole v => simp only [List.cons_append,holes,afterPieces,ih]
    | covered v cs => exact ih v

def verified (two : Bool) (ss : Array Side) (l u : Int) (ps : List Piece) (gaps : List (Int×Int)) :=
  afterPieces l ps=u ∧ band two ss u l ps=true ∧ holes l ps=gaps

theorem verified_nil (two : Bool) (ss : Array Side) (l : Int) : verified two ss l l [] [] := by
  simp [verified,afterPieces,band,holes]

theorem verified_append {two : Bool} {ss : Array Side} {l m u : Int} {xs ys a b}
    (x : verified two ss l m xs a) (y : verified two ss m u ys b) :
    verified two ss l u (xs++ys) (a++b) := by
  have e (ps : List Piece) (v : Int) : afterPieces v (ps++ys) = afterPieces (afterPieces v ps) ys := by
    induction ps generalizing v with
    | nil => rfl
    | cons head ps ih =>
      cases head with
      | hole t => exact ih t
      | covered t cs => exact ih t
  exact ⟨by rw [e,x.1,y.1],append_band x.1 x.2.1 y.2.1,
    by rw [holes_append,x.1,x.2.2,y.2.2]⟩

end HeptagonalRawGeometry
#print axioms HeptagonalRawGeometry.verified_append
