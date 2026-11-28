import CatalogTriage.A336431.Closure.JoinedLean.LaterCells.Initial
import CatalogTriage.A336431.Closure.JoinedLean.LaterCells.Geometry0
import CatalogTriage.A336431.Closure.JoinedLean.LaterCells.Geometry1
import CatalogTriage.A336431.Closure.JoinedLean.LaterCells.Geometry2
import CatalogTriage.A336431.Closure.JoinedLean.LaterCells.Geometry3
import CatalogTriage.A336431.Closure.JoinedLean.LaterCells.Step1
import CatalogTriage.A336431.Closure.JoinedLean.LaterCells.Step2
import CatalogTriage.A336431.Closure.JoinedLean.LaterCells.Step3
namespace HeptagonalAnnulus.Joined.LaterCells.Oct8
theorem physical {n : ℕ} (hl : 1048576000000000 ≤ n) (hu : n ≤ 1055139840000000) : TwoPractical n := by
  have lower : (1048576000000000:ℤ) ≤ n := by exact_mod_cast hl
  have upper : (n:ℤ) ≤ 1055139840000000 := by exact_mod_cast hu
  by_contra bad
  have h0 := first (n:=n) (h:=8) (inv:=80530637) valid0
    (by change 5*(256*80000:ℤ)^2 ≤ 2*(n:ℤ); norm_num <;> omega)
    (by change 2*(n:ℤ) ≤ 5*(256*80250:ℤ)^2; norm_num <;> omega)
    (by decide) initial_checked bad
  have h1 := subsequent bank1 h0 bad
    (Window.sound_next (d:=320) (x:=6) (y:=1) valid1 5 (by decide) (by decide)
      (by change 5*(320*64000:ℤ)^2 ≤ 2*(n:ℤ); norm_num <;> omega)
      (by change 2*(n:ℤ) ≤ 5*(320*64200:ℤ)^2; norm_num <;> omega))
    (by decide) (by decide) step1
  have h2 := subsequent bank2 h1 bad
    (Window.sound_next (d:=200) (x:=3) (y:=2) valid2 5 (by decide) (by decide)
      (by change 5*(200*102400:ℤ)^2 ≤ 2*(n:ℤ); norm_num <;> omega)
      (by change 2*(n:ℤ) ≤ 5*(200*102720:ℤ)^2; norm_num <;> omega))
    (by decide) (by decide) step2
  have h3 := subsequent bank3 h2 bad
    (Window.sound_next (d:=250) (x:=1) (y:=3) valid3 5 (by decide) (by decide)
      (by change 5*(250*81920:ℤ)^2 ≤ 2*(n:ℤ); norm_num <;> omega)
      (by change 2*(n:ℤ) ≤ 5*(250*82176:ℤ)^2; norm_num <;> omega))
    (by decide) (by decide) step3
  exact empty_impossible h3
end HeptagonalAnnulus.Joined.LaterCells.Oct8
#print axioms HeptagonalAnnulus.Joined.LaterCells.Oct8.physical
