import OMAStatements.S_oeis_a336431

/-!
# The two independent conjectures stated by Sun in A336431

The heptagonal claim includes positivity and the precise list of singleton counts. The
pentagonal claim allows any signed integer index. A complete constructive proof of the
second claim uses four intersecting practical-multiplier intervals and a finite start.
-/

namespace OMA.R_oeis_a336431_R1

def H1 : Prop := OMA.S_oeis_a336431.conjectureOne

def H2 : Prop := OMA.S_oeis_a336431.conjectureTwo

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a336431.main := by
  exact fun h₁ h₂ => ⟨h₁, h₂⟩

end OMA.R_oeis_a336431_R1
