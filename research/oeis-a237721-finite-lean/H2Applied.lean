import QuarticPrimeCounts.CompanionLink
import QuarticPrimeCounts.WheelBundle.Complete

theorem OMA.a237721_H2 : OMA.R_oeis_a237721_R1.H2 :=
  A237721Net.Cover.finite_supply

theorem OMA.a237721_of_schoenfeld : OMA.R_oeis_a237721_R1.H1 →
    type_of% @OMA.S_oeis_a237721.main := fun h =>
  OMA.R_oeis_a237721_R1.main h OMA.a237721_H2

#print axioms OMA.a237721_H2
#print axioms OMA.a237721_of_schoenfeld

