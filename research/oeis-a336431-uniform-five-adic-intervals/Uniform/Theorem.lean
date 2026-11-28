import CatalogTriage.A336431.Closure.JoinedLean.LaterCells.Uniform.Numbers
import CatalogTriage.A336431.Closure.JoinedLean.LaterCells.Data
import CatalogTriage.A336431.Closure.JoinedLean.LaterCells.Uniform.Tape1
import CatalogTriage.A336431.Closure.JoinedLean.Geometry
import CatalogTriage.A336431.Closure.JoinedLean.LaterCells.Uniform.Tape2
import CatalogTriage.A336431.Closure.JoinedLean.LaterCells.Uniform.Tape3
import CatalogTriage.A336431.Closure.JoinedLean.LaterCells.UniformCore
import CatalogTriage.A336431.Closure.JoinedLean.LaterCells.Uniform.Initial
import CatalogTriage.A336431.Closure.JoinedLean.LaterCells.Geometry0
import CatalogTriage.A336431.Closure.JoinedLean.LaterCells.Uniform.Step1
import CatalogTriage.A336431.Closure.JoinedLean.LaterCells.Uniform.Step2
import CatalogTriage.A336431.Closure.JoinedLean.LaterCells.Uniform.Step3

namespace HeptagonalAnnulus.Joined.LaterCells.Uniform
def mark0 : List Segment := [⟨39372799360,39372800640,144216948735⟩,⟨39372799360,39372800640,144216948736⟩,⟨39372799360,39372800640,144216948737⟩,⟨39372799360,39372800640,144216948738⟩,⟨39372799360,39372800640,144216948739⟩,⟨65484799360,65484800640,65498251263⟩,⟨65484799360,65484800640,65498251264⟩,⟨65484799360,65484800640,65498251265⟩,⟨65484799360,65484800640,65498251266⟩,⟨65484799360,65484800640,65498251267⟩,⟨144230399360,144230400640,353932148735⟩,⟨144230399360,144230400640,353932148736⟩,⟨144230399360,144230400640,353932148737⟩,⟨144230399360,144230400640,353932148738⟩,⟨144230399360,144230400640,353932148739⟩,⟨170342399360,170342400640,275213451263⟩,⟨170342399360,170342400640,275213451264⟩,⟨170342399360,170342400640,275213451265⟩,⟨170342399360,170342400640,275213451266⟩,⟨170342399360,170342400640,275213451267⟩]
def mark1 : List Segment := [⟨39372799360,39372800640,353932148735⟩,⟨39372799360,39372800640,353932148736⟩,⟨39372799360,39372800640,353932148737⟩,⟨39372799360,39372800640,353932148738⟩,⟨39372799360,39372800640,353932148739⟩,⟨65484799360,65484800640,275213451263⟩,⟨65484799360,65484800640,275213451264⟩,⟨65484799360,65484800640,275213451265⟩,⟨65484799360,65484800640,275213451266⟩,⟨65484799360,65484800640,275213451267⟩,⟨458803199360,458803200640,773362548735⟩,⟨458803199360,458803200640,773362548736⟩,⟨458803199360,458803200640,773362548737⟩,⟨458803199360,458803200640,773362548738⟩,⟨458803199360,458803200640,773362548739⟩,⟨484915199360,484915200640,694643851263⟩,⟨484915199360,484915200640,694643851264⟩,⟨484915199360,484915200640,694643851265⟩,⟨484915199360,484915200640,694643851266⟩,⟨484915199360,484915200640,694643851267⟩,⟨563660799360,563660800640,1402508148735⟩,⟨563660799360,563660800640,1402508148736⟩,⟨563660799360,563660800640,1402508148737⟩,⟨563660799360,563660800640,1402508148738⟩,⟨563660799360,563660800640,1402508148739⟩,⟨589772799360,589772800640,1323789451263⟩,⟨589772799360,589772800640,1323789451264⟩,⟨589772799360,589772800640,1323789451265⟩,⟨589772799360,589772800640,1323789451266⟩,⟨589772799360,589772800640,1323789451267⟩,⟨983091199360,983091200640,1821938548735⟩,⟨983091199360,983091200640,1821938548736⟩,⟨983091199360,983091200640,1821938548737⟩,⟨983091199360,983091200640,1821938548738⟩,⟨983091199360,983091200640,1821938548739⟩,⟨1009203199360,1009203200640,1743219851263⟩,⟨1009203199360,1009203200640,1743219851264⟩,⟨1009203199360,1009203200640,1743219851265⟩,⟨1009203199360,1009203200640,1743219851266⟩,⟨1009203199360,1009203200640,1743219851267⟩]
def z1 : List Interval := HeptagonalPlain.Uniform.z1
def o1 : List Interval := HeptagonalPlain.Uniform.o1
def win1 : Window := ⟨64000,64200,z1,o1⟩
def mark2 : List Segment := [⟨458803199500,458803200500,1821938548735⟩,⟨458803199500,458803200500,1821938548736⟩,⟨458803199500,458803200500,1821938548737⟩,⟨458803199500,458803200500,1821938548738⟩,⟨458803199500,458803200500,1821938548739⟩,⟨458803199500,458803200500,4967666548735⟩,⟨458803199500,458803200500,4967666548736⟩,⟨458803199500,458803200500,4967666548737⟩,⟨458803199500,458803200500,4967666548738⟩,⟨458803199500,458803200500,4967666548739⟩,⟨983091199500,983091200500,2870514548735⟩,⟨983091199500,983091200500,2870514548736⟩,⟨983091199500,983091200500,2870514548737⟩,⟨983091199500,983091200500,2870514548738⟩,⟨983091199500,983091200500,2870514548739⟩,⟨983091199500,983091200500,4967666548735⟩,⟨983091199500,983091200500,4967666548736⟩,⟨983091199500,983091200500,4967666548737⟩,⟨983091199500,983091200500,4967666548738⟩,⟨983091199500,983091200500,4967666548739⟩,⟨1009203199500,1009203200500,1743219851263⟩,⟨1009203199500,1009203200500,1743219851264⟩,⟨1009203199500,1009203200500,1743219851265⟩,⟨1009203199500,1009203200500,1743219851266⟩,⟨1009203199500,1009203200500,1743219851267⟩,⟨1009203199500,1009203200500,4888947851263⟩,⟨1009203199500,1009203200500,4888947851264⟩,⟨1009203199500,1009203200500,4888947851265⟩,⟨1009203199500,1009203200500,4888947851266⟩,⟨1009203199500,1009203200500,4888947851267⟩,⟨1087948799500,1087948800500,2451084148735⟩,⟨1087948799500,1087948800500,2451084148736⟩,⟨1087948799500,1087948800500,2451084148737⟩,⟨1087948799500,1087948800500,2451084148738⟩,⟨1087948799500,1087948800500,2451084148739⟩,⟨1087948799500,1087948800500,5596812148735⟩,⟨1087948799500,1087948800500,5596812148736⟩,⟨1087948799500,1087948800500,5596812148737⟩,⟨1087948799500,1087948800500,5596812148738⟩,⟨1087948799500,1087948800500,5596812148739⟩,⟨1533491199500,1533491200500,2791795851263⟩,⟨1533491199500,1533491200500,2791795851264⟩,⟨1533491199500,1533491200500,2791795851265⟩,⟨1533491199500,1533491200500,2791795851266⟩,⟨1533491199500,1533491200500,2791795851267⟩,⟨1533491199500,1533491200500,4888947851263⟩,⟨1533491199500,1533491200500,4888947851264⟩,⟨1533491199500,1533491200500,4888947851265⟩,⟨1533491199500,1533491200500,4888947851266⟩,⟨1533491199500,1533491200500,4888947851267⟩,⟨1612236799500,1612236800500,3499660148735⟩,⟨1612236799500,1612236800500,3499660148736⟩,⟨1612236799500,1612236800500,3499660148737⟩,⟨1612236799500,1612236800500,3499660148738⟩,⟨1612236799500,1612236800500,3499660148739⟩,⟨1612236799500,1612236800500,5596812148735⟩,⟨1612236799500,1612236800500,5596812148736⟩,⟨1612236799500,1612236800500,5596812148737⟩,⟨1612236799500,1612236800500,5596812148738⟩,⟨1612236799500,1612236800500,5596812148739⟩,⟨1638348799500,1638348800500,2372365451263⟩,⟨1638348799500,1638348800500,2372365451264⟩,⟨1638348799500,1638348800500,2372365451265⟩,⟨1638348799500,1638348800500,2372365451266⟩,⟨1638348799500,1638348800500,2372365451267⟩,⟨1638348799500,1638348800500,5518093451263⟩,⟨1638348799500,1638348800500,5518093451264⟩,⟨1638348799500,1638348800500,5518093451265⟩,⟨1638348799500,1638348800500,5518093451266⟩,⟨1638348799500,1638348800500,5518093451267⟩,⟨2162636799500,2162636800500,3420941451263⟩,⟨2162636799500,2162636800500,3420941451264⟩,⟨2162636799500,2162636800500,3420941451265⟩,⟨2162636799500,2162636800500,3420941451266⟩,⟨2162636799500,2162636800500,3420941451267⟩,⟨2162636799500,2162636800500,5518093451263⟩,⟨2162636799500,2162636800500,5518093451264⟩,⟨2162636799500,2162636800500,5518093451265⟩,⟨2162636799500,2162636800500,5518093451266⟩,⟨2162636799500,2162636800500,5518093451267⟩,⟨3080243199500,3080243200500,4967666548735⟩,⟨3080243199500,3080243200500,4967666548736⟩,⟨3080243199500,3080243200500,4967666548737⟩,⟨3080243199500,3080243200500,4967666548738⟩,⟨3080243199500,3080243200500,4967666548739⟩,⟨3080243199500,3080243200500,7064818548735⟩,⟨3080243199500,3080243200500,7064818548736⟩,⟨3080243199500,3080243200500,7064818548737⟩,⟨3080243199500,3080243200500,7064818548738⟩,⟨3080243199500,3080243200500,7064818548739⟩,⟨3604531199500,3604531200500,4967666548735⟩,⟨3604531199500,3604531200500,4967666548736⟩,⟨3604531199500,3604531200500,4967666548737⟩,⟨3604531199500,3604531200500,4967666548738⟩,⟨3604531199500,3604531200500,4967666548739⟩,⟨3604531199500,3604531200500,8113394548735⟩,⟨3604531199500,3604531200500,8113394548736⟩,⟨3604531199500,3604531200500,8113394548737⟩,⟨3604531199500,3604531200500,8113394548738⟩,⟨3604531199500,3604531200500,8113394548739⟩,⟨3630643199500,3630643200500,4888947851263⟩,⟨3630643199500,3630643200500,4888947851264⟩,⟨3630643199500,3630643200500,4888947851265⟩,⟨3630643199500,3630643200500,4888947851266⟩,⟨3630643199500,3630643200500,4888947851267⟩,⟨3630643199500,3630643200500,6986099851263⟩,⟨3630643199500,3630643200500,6986099851264⟩,⟨3630643199500,3630643200500,6986099851265⟩,⟨3630643199500,3630643200500,6986099851266⟩,⟨3630643199500,3630643200500,6986099851267⟩,⟨3709388799500,3709388800500,5596812148735⟩,⟨3709388799500,3709388800500,5596812148736⟩,⟨3709388799500,3709388800500,5596812148737⟩,⟨3709388799500,3709388800500,5596812148738⟩,⟨3709388799500,3709388800500,5596812148739⟩,⟨3709388799500,3709388800500,7693964148735⟩,⟨3709388799500,3709388800500,7693964148736⟩,⟨3709388799500,3709388800500,7693964148737⟩,⟨3709388799500,3709388800500,7693964148738⟩,⟨3709388799500,3709388800500,7693964148739⟩,⟨4154931199500,4154931200500,4888947851263⟩,⟨4154931199500,4154931200500,4888947851264⟩,⟨4154931199500,4154931200500,4888947851265⟩,⟨4154931199500,4154931200500,4888947851266⟩,⟨4154931199500,4154931200500,4888947851267⟩,⟨4154931199500,4154931200500,8034675851263⟩,⟨4154931199500,4154931200500,8034675851264⟩,⟨4154931199500,4154931200500,8034675851265⟩,⟨4154931199500,4154931200500,8034675851266⟩,⟨4154931199500,4154931200500,8034675851267⟩,⟨4233676799500,4233676800500,5596812148735⟩,⟨4233676799500,4233676800500,5596812148736⟩,⟨4233676799500,4233676800500,5596812148737⟩,⟨4233676799500,4233676800500,5596812148738⟩,⟨4233676799500,4233676800500,5596812148739⟩,⟨4233676799500,4233676800500,8742540148735⟩,⟨4233676799500,4233676800500,8742540148736⟩,⟨4233676799500,4233676800500,8742540148737⟩,⟨4233676799500,4233676800500,8742540148738⟩,⟨4233676799500,4233676800500,8742540148739⟩,⟨4259788799500,4259788800500,5518093451263⟩,⟨4259788799500,4259788800500,5518093451264⟩,⟨4259788799500,4259788800500,5518093451265⟩,⟨4259788799500,4259788800500,5518093451266⟩,⟨4259788799500,4259788800500,5518093451267⟩,⟨4259788799500,4259788800500,7615245451263⟩,⟨4259788799500,4259788800500,7615245451264⟩,⟨4259788799500,4259788800500,7615245451265⟩,⟨4259788799500,4259788800500,7615245451266⟩,⟨4259788799500,4259788800500,7615245451267⟩,⟨4784076799500,4784076800500,5518093451263⟩,⟨4784076799500,4784076800500,5518093451264⟩,⟨4784076799500,4784076800500,5518093451265⟩,⟨4784076799500,4784076800500,5518093451266⟩,⟨4784076799500,4784076800500,5518093451267⟩,⟨4784076799500,4784076800500,8663821451263⟩,⟨4784076799500,4784076800500,8663821451264⟩,⟨4784076799500,4784076800500,8663821451265⟩,⟨4784076799500,4784076800500,8663821451266⟩,⟨4784076799500,4784076800500,8663821451267⟩]
def z2 : List Interval := HeptagonalPlain.Uniform.z2
def o2 : List Interval := HeptagonalPlain.Uniform.o2
def win2 : Window := ⟨102400,102720,z2,o2⟩
def mark3 : List Segment := []
def z3 : List Interval := HeptagonalPlain.Uniform.z3
def o3 : List Interval := HeptagonalPlain.Uniform.o3
def win3 : Window := ⟨81920,82176,z3,o3⟩
end HeptagonalAnnulus.Joined.LaterCells.Uniform
#print axioms HeptagonalAnnulus.Joined.LaterCells.Uniform.mark0

namespace HeptagonalAnnulus.Joined.Depth.UniBand64000_64200

def rows : Array SideCertificate := #[
  ⟨5,4,61059,true⟩,
  ⟨5,4,61059,false⟩,
  ⟨6,3,63706,true⟩,
  ⟨6,3,63706,false⟩,
  ⟨6,4,50347,true⟩,
  ⟨6,4,50347,false⟩,
  ⟨7,3,62187,true⟩,
  ⟨7,3,62187,false⟩,
  ⟨7,4,0,false⟩,
  ⟨8,2,63885,true⟩,
  ⟨8,2,63885,false⟩,
  ⟨8,3,55690,true⟩,
  ⟨8,3,55690,false⟩,
  ⟨8,4,0,false⟩,
  ⟨9,2,62924,true⟩,
  ⟨9,2,62924,false⟩,
  ⟨9,3,6015,true⟩,
  ⟨9,3,6015,false⟩,
  ⟨9,4,0,false⟩,
  ⟨10,2,58924,true⟩,
  ⟨10,2,58924,false⟩,
  ⟨10,3,0,false⟩,
  ⟨10,4,0,false⟩,
  ⟨11,1,63413,true⟩,
  ⟨11,1,63413,false⟩,
  ⟨11,2,39012,true⟩,
  ⟨11,2,39012,false⟩,
  ⟨11,3,0,false⟩,
  ⟨11,4,0,false⟩,
  ⟨12,1,60985,true⟩,
  ⟨12,1,60985,false⟩,
  ⟨12,2,0,false⟩,
  ⟨12,3,0,false⟩,
  ⟨12,4,0,false⟩,
  ⟨13,0,63782,true⟩,
  ⟨13,0,63782,false⟩,
  ⟨13,1,50112,true⟩,
  ⟨13,1,50112,false⟩,
  ⟨13,2,0,false⟩,
  ⟨13,3,0,false⟩,
  ⟨13,4,0,false⟩,
  ⟨14,0,62507,true⟩,
  ⟨14,0,62507,false⟩,
  ⟨14,1,0,false⟩,
  ⟨14,2,0,false⟩,
  ⟨14,3,0,false⟩,
  ⟨14,4,0,false⟩,
  ⟨15,0,57121,true⟩,
  ⟨15,0,57121,false⟩,
  ⟨15,1,0,false⟩,
  ⟨15,2,0,false⟩,
  ⟨15,3,0,false⟩,
  ⟨15,4,0,false⟩,
  ⟨16,0,26187,true⟩,
  ⟨16,0,26187,false⟩,
  ⟨16,1,0,false⟩,
  ⟨16,2,0,false⟩,
  ⟨16,3,0,false⟩,
  ⟨16,4,0,false⟩,
  ⟨17,0,0,false⟩,
  ⟨17,1,0,false⟩,
  ⟨17,2,0,false⟩,
  ⟨17,3,0,false⟩,
  ⟨17,4,0,false⟩,
  ⟨18,0,0,false⟩,
  ⟨18,1,0,false⟩,
  ⟨18,2,0,false⟩,
  ⟨18,3,0,false⟩,
  ⟨18,4,0,false⟩
]
private theorem rows_checked : rows.all (SideCertificate.checks 64000 64200 18 4)=true := by
  decide +kernel

deriving instance DecidableEq for Side

private theorem sides_eq : sides=rows.map (SideCertificate.side 64000) := by decide +kernel

theorem bank_sound {n a b : ℕ} (s : ℕ) (hs : s=2^a*5^b)
    (lo : 5*((s:ℤ)*64000)^2 ≤ 2*(n:ℤ)) (hi : 2*(n:ℤ) ≤ 5*((s:ℤ)*64200)^2) :
    BankSound n ((s:ℤ)*327680000) (fun z=>HoleAt s z 0 oneTape) (fun z=>HoleAt s z 0 twoTape) := by
  have hs0 : 0<(s:ℤ) := by rw [hs]; positivity
  apply bank_of_depth hs0 sides oneTape twoTape _ oneTape_checked twoTape_checked
  rw [sides_eq]
  have hM : period 18 4=327680000 := by decide
  simpa only [hM] using certified_sides rows rows_checked s hs lo hi
#print axioms bank_sound
end HeptagonalAnnulus.Joined.Depth.UniBand64000_64200

namespace HeptagonalAnnulus.Joined.LaterCells.Uniform
open HeptagonalAnnulus.Joined.Depth
open HeptagonalAnnulus.Joined.Depth.UniBand64000_64200
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem zEq1 : listedHoles 0 oneTape=z1 := by decide +kernel
private theorem oEq1 : listedHoles 0 twoTape=o1 := by decide +kernel
theorem valid1 : win1.Valid := by
  intro n a b s form lo hi
  have h := bank_sound (n:=n) s form lo hi
  rw [depth_aperture s _ zEq1,depth_aperture s _ oEq1] at h
  exact h
end HeptagonalAnnulus.Joined.LaterCells.Uniform
#print axioms HeptagonalAnnulus.Joined.LaterCells.Uniform.valid1

namespace HeptagonalAnnulus.Joined.Depth.UniBand102400_102720

def rows : Array SideCertificate := #[
  ⟨5,4,100787,true⟩,
  ⟨5,4,100787,false⟩,
  ⟨6,4,94682,true⟩,
  ⟨6,4,94682,false⟩,
  ⟨7,3,101475,true⟩,
  ⟨7,3,101475,false⟩,
  ⟨7,4,64642,true⟩,
  ⟨7,4,64642,false⟩,
  ⟨8,3,97628,true⟩,
  ⟨8,3,97628,false⟩,
  ⟨8,4,0,false⟩,
  ⟨9,2,101928,true⟩,
  ⟨9,2,101928,false⟩,
  ⟨9,3,80412,true⟩,
  ⟨9,3,80412,false⟩,
  ⟨9,4,0,false⟩,
  ⟨10,2,99508,true⟩,
  ⟨10,2,99508,false⟩,
  ⟨10,3,0,false⟩,
  ⟨10,4,0,false⟩,
  ⟨11,1,102230,true⟩,
  ⟨11,1,102230,false⟩,
  ⟨11,2,89173,true⟩,
  ⟨11,2,89173,false⟩,
  ⟨11,3,0,false⟩,
  ⟨11,4,0,false⟩,
  ⟨12,1,100743,true⟩,
  ⟨12,1,100743,false⟩,
  ⟨12,2,12280,true⟩,
  ⟨12,2,12280,false⟩,
  ⟨12,3,0,false⟩,
  ⟨12,4,0,false⟩,
  ⟨13,1,94558,true⟩,
  ⟨13,1,94558,false⟩,
  ⟨13,2,0,false⟩,
  ⟨13,3,0,false⟩,
  ⟨13,4,0,false⟩,
  ⟨14,0,101671,true⟩,
  ⟨14,0,101671,false⟩,
  ⟨14,1,64104,true⟩,
  ⟨14,1,64104,false⟩,
  ⟨14,2,0,false⟩,
  ⟨14,3,0,false⟩,
  ⟨14,4,0,false⟩,
  ⟨15,0,98452,true⟩,
  ⟨15,0,98452,false⟩,
  ⟨15,1,0,false⟩,
  ⟨15,2,0,false⟩,
  ⟨15,3,0,false⟩,
  ⟨15,4,0,false⟩,
  ⟨16,0,84354,true⟩,
  ⟨16,0,84354,false⟩,
  ⟨16,1,0,false⟩,
  ⟨16,2,0,false⟩,
  ⟨16,3,0,false⟩,
  ⟨16,4,0,false⟩,
  ⟨17,0,0,false⟩,
  ⟨17,1,0,false⟩,
  ⟨17,2,0,false⟩,
  ⟨17,3,0,false⟩,
  ⟨17,4,0,false⟩,
  ⟨18,0,0,false⟩,
  ⟨18,1,0,false⟩,
  ⟨18,2,0,false⟩,
  ⟨18,3,0,false⟩,
  ⟨18,4,0,false⟩
]
private theorem rows_checked : rows.all (SideCertificate.checks 102400 102720 18 4)=true := by
  decide +kernel

deriving instance DecidableEq for Side

private theorem sides_eq : sides=rows.map (SideCertificate.side 102400) := by decide +kernel

theorem bank_sound {n a b : ℕ} (s : ℕ) (hs : s=2^a*5^b)
    (lo : 5*((s:ℤ)*102400)^2 ≤ 2*(n:ℤ)) (hi : 2*(n:ℤ) ≤ 5*((s:ℤ)*102720)^2) :
    BankSound n ((s:ℤ)*327680000) (fun z=>HoleAt s z 0 oneTape) (fun z=>HoleAt s z 0 twoTape) := by
  have hs0 : 0<(s:ℤ) := by rw [hs]; positivity
  apply bank_of_depth hs0 sides oneTape twoTape _ oneTape_checked twoTape_checked
  rw [sides_eq]
  have hM : period 18 4=327680000 := by decide
  simpa only [hM] using certified_sides rows rows_checked s hs lo hi
#print axioms bank_sound
end HeptagonalAnnulus.Joined.Depth.UniBand102400_102720

namespace HeptagonalAnnulus.Joined.LaterCells.Uniform
open HeptagonalAnnulus.Joined.Depth
open HeptagonalAnnulus.Joined.Depth.UniBand102400_102720
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem zEq2 : listedHoles 0 oneTape=z2 := by decide +kernel
private theorem oEq2 : listedHoles 0 twoTape=o2 := by decide +kernel
theorem valid2 : win2.Valid := by
  intro n a b s form lo hi
  have h := bank_sound (n:=n) s form lo hi
  rw [depth_aperture s _ zEq2,depth_aperture s _ oEq2] at h
  exact h
end HeptagonalAnnulus.Joined.LaterCells.Uniform
#print axioms HeptagonalAnnulus.Joined.LaterCells.Uniform.valid2

namespace HeptagonalAnnulus.Joined.Depth.UniBand81920_82176

def rows : Array SideCertificate := #[
  ⟨5,4,79746,true⟩,
  ⟨5,4,79746,false⟩,
  ⟨6,3,81791,true⟩,
  ⟨6,3,81791,false⟩,
  ⟨6,4,71876,true⟩,
  ⟨6,4,71876,false⟩,
  ⟨7,3,80614,true⟩,
  ⟨7,3,80614,false⟩,
  ⟨7,4,19493,true⟩,
  ⟨7,4,19493,false⟩,
  ⟨8,3,75715,true⟩,
  ⟨8,3,75715,false⟩,
  ⟨8,4,0,false⟩,
  ⟨9,2,81184,true⟩,
  ⟨9,2,81184,false⟩,
  ⟨9,3,51649,true⟩,
  ⟨9,3,51649,false⟩,
  ⟨9,4,0,false⟩,
  ⟨10,2,78124,true⟩,
  ⟨10,2,78124,false⟩,
  ⟨10,3,0,false⟩,
  ⟨10,4,0,false⟩,
  ⟨11,1,81563,true⟩,
  ⟨11,1,81563,false⟩,
  ⟨11,2,64446,true⟩,
  ⟨11,2,64446,false⟩,
  ⟨11,3,0,false⟩,
  ⟨11,4,0,false⟩,
  ⟨12,1,79690,true⟩,
  ⟨12,1,79690,false⟩,
  ⟨12,2,0,false⟩,
  ⟨12,3,0,false⟩,
  ⟨12,4,0,false⟩,
  ⟨13,0,81850,true⟩,
  ⟨13,0,81850,false⟩,
  ⟨13,1,71712,true⟩,
  ⟨13,1,71712,false⟩,
  ⟨13,2,0,false⟩,
  ⟨13,3,0,false⟩,
  ⟨13,4,0,false⟩,
  ⟨14,0,80860,true⟩,
  ⟨14,0,80860,false⟩,
  ⟨14,1,17626,true⟩,
  ⟨14,1,17626,false⟩,
  ⟨14,2,0,false⟩,
  ⟨14,3,0,false⟩,
  ⟨14,4,0,false⟩,
  ⟨15,0,76773,true⟩,
  ⟨15,0,76773,false⟩,
  ⟨15,1,0,false⟩,
  ⟨15,2,0,false⟩,
  ⟨15,3,0,false⟩,
  ⟨15,4,0,false⟩,
  ⟨16,0,57594,true⟩,
  ⟨16,0,57594,false⟩,
  ⟨16,1,0,false⟩,
  ⟨16,2,0,false⟩,
  ⟨16,3,0,false⟩,
  ⟨16,4,0,false⟩,
  ⟨17,0,0,false⟩,
  ⟨17,1,0,false⟩,
  ⟨17,2,0,false⟩,
  ⟨17,3,0,false⟩,
  ⟨17,4,0,false⟩,
  ⟨18,0,0,false⟩,
  ⟨18,1,0,false⟩,
  ⟨18,2,0,false⟩,
  ⟨18,3,0,false⟩,
  ⟨18,4,0,false⟩
]
private theorem rows_checked : rows.all (SideCertificate.checks 81920 82176 18 4)=true := by
  decide +kernel

deriving instance DecidableEq for Side

private theorem sides_eq : sides=rows.map (SideCertificate.side 81920) := by decide +kernel

theorem bank_sound {n a b : ℕ} (s : ℕ) (hs : s=2^a*5^b)
    (lo : 5*((s:ℤ)*81920)^2 ≤ 2*(n:ℤ)) (hi : 2*(n:ℤ) ≤ 5*((s:ℤ)*82176)^2) :
    BankSound n ((s:ℤ)*327680000) (fun z=>HoleAt s z 0 oneTape) (fun z=>HoleAt s z 0 twoTape) := by
  have hs0 : 0<(s:ℤ) := by rw [hs]; positivity
  apply bank_of_depth hs0 sides oneTape twoTape _ oneTape_checked twoTape_checked
  rw [sides_eq]
  have hM : period 18 4=327680000 := by decide
  simpa only [hM] using certified_sides rows rows_checked s hs lo hi
#print axioms bank_sound
end HeptagonalAnnulus.Joined.Depth.UniBand81920_82176

namespace HeptagonalAnnulus.Joined.LaterCells.Uniform
open HeptagonalAnnulus.Joined.Depth
open HeptagonalAnnulus.Joined.Depth.UniBand81920_82176
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem zEq3 : listedHoles 0 oneTape=z3 := by decide +kernel
private theorem oEq3 : listedHoles 0 twoTape=o3 := by decide +kernel
theorem valid3 : win3.Valid := by
  intro n a b s form lo hi
  have h := bank_sound (n:=n) s form lo hi
  rw [depth_aperture s _ zEq3,depth_aperture s _ oEq3] at h
  exact h
end HeptagonalAnnulus.Joined.LaterCells.Uniform
#print axioms HeptagonalAnnulus.Joined.LaterCells.Uniform.valid3

namespace HeptagonalAnnulus.Joined.LaterCells.Uniform
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem pack0 : mark0.map pack=HeptagonalPlain.Uniform.mark0 := by decide +kernel
private theorem pack1 : mark1.map pack=HeptagonalPlain.Uniform.mark1 := by decide +kernel
private theorem pack2 : mark2.map pack=HeptagonalPlain.Uniform.mark2 := by decide +kernel
private theorem pack3 : mark3.map pack=HeptagonalPlain.Uniform.mark3 := by decide +kernel
private theorem initial : HeptagonalPlain.anyStart 640 67108864 209715200000
    Oct8.z0 Oct8.o0 (fun l u c=>inside mark0 ⟨l,u,c⟩)=true := by
  simpa only [inside_plain,pack0] using (show HeptagonalPlain.anyStart 640 67108864 209715200000
    Oct8.z0 Oct8.o0 (HeptagonalPlain.contains HeptagonalPlain.Uniform.mark0)=true from HeptagonalPlain.Uniform.start_checked)
private theorem t1 : mark0.all (fun r=>HeptagonalPlain.stepRow 209715200000 262144000000 800 r.lo r.hi r.sum
    z1 o1 (fun l u c=>inside mark1 ⟨l,u,c⟩))=true := by
  rw [step_plain,pack0,pack1] <;> exact HeptagonalPlain.Uniform.step1
private theorem t2 : mark1.all (fun r=>HeptagonalPlain.stepRow 1048576000000 163840000000 500 r.lo r.hi r.sum
    z2 o2 (fun l u c=>inside mark2 ⟨l,u,c⟩))=true := by
  rw [step_plain,pack1,pack2] <;> exact HeptagonalPlain.Uniform.step2
private theorem t3 : mark2.all (fun r=>HeptagonalPlain.stepRow 5242880000000 204800000000 625 r.lo r.hi r.sum
    z3 o3 (fun l u c=>inside mark3 ⟨l,u,c⟩))=true := by
  rw [step_plain,pack2,pack3] <;> exact HeptagonalPlain.Uniform.step3
theorem every_octave {j n : ℕ}
    (lower : 5*((2:ℤ)^(j+7)*80000)^2 ≤ 2*(n:ℤ))
    (upper : 2*(n:ℤ) ≤ 5*((2:ℤ)^(j+7)*80250)^2) : TwoPractical n := by
  let R : ℤ := (2:ℤ)^j
  have pos : 0<R := by dsimp [R]; positivity
  have dyad : (2:ℤ)^(j+25+1)=R*67108864 := by
    rw [show j+25+1=j+26 by omega,pow_add] <;> rfl
  have localp (b : ℕ) : period (j+25) b = R*(67108864*5^b) := by
    unfold period;rw [dyad] <;> ring
  by_contra bad
  have bank0 : BankSound n (R*41943040000) (aperture (R*128) Oct8.z0) (aperture (R*128) Oct8.o0) := by
    have raw := @Oct8.valid0 n (j+7) 0 (2^j*128)
      (by rw [pow_add]; norm_num <;> ring)
      (by change 5*((((2^j*128 : ℕ):ℤ))*80000)^2 ≤ 2*(n:ℤ);
          convert lower using 1 <;> push_cast <;> rw [pow_add] <;> norm_num <;> ring)
      (by change 2*(n:ℤ) ≤ 5*((((2^j*128 : ℕ):ℤ))*80250)^2;
          convert upper using 1 <;> push_cast <;> rw [pow_add] <;> norm_num <;> ring)
    change BankSound n ((((2^j*128 : ℕ):ℤ))*327680000) (aperture (((2^j*128 : ℕ):ℤ)) Oct8.z0) (aperture (((2^j*128 : ℕ):ℤ)) Oct8.o0) at raw
    push_cast at raw
    have number : (R*128)*327680000=R*41943040000 := by ring
    rw [←number]; exact raw
  have p0 : period (j+25) 4= R*41943040000 := by simpa only [show (67108864*5^4:ℤ)=41943040000 by decide] using localp 4
  have h0 := projected_initial (n:=n) (a:=j+25) (b:=4) (d:=128)
    pos (by decide : (0:ℤ)<67108864) p0 dyad (by rw [p0];exact bank0) initial bad
  have bank1 : BankSound n (R*52428800000) (aperture (R*160) z1) (aperture (R*160) o1) := by
    have raw := @valid1 n (j+5) 1 (2^j*160)
      (by rw [pow_add]; norm_num <;> ring)
      (by change 5*((((2^j*160 : ℕ):ℤ))*64000)^2 ≤ 2*(n:ℤ);
          convert lower using 1 <;> push_cast <;> rw [pow_add] <;> norm_num <;> ring)
      (by change 2*(n:ℤ) ≤ 5*((((2^j*160 : ℕ):ℤ))*64200)^2;
          convert upper using 1 <;> push_cast <;> rw [pow_add] <;> norm_num <;> ring)
    change BankSound n ((((2^j*160 : ℕ):ℤ))*327680000) (aperture (((2^j*160 : ℕ):ℤ)) z1) (aperture (((2^j*160 : ℕ):ℤ)) o1) at raw
    push_cast at raw
    have number : (R*160)*327680000=R*52428800000 := by ring
    rw [←number]; exact raw
  have p1 : period (j+25) 5= R*209715200000 := by simpa only [show (67108864*5^5:ℤ)=209715200000 by decide] using localp 5
  have h1 := projected_next (B:=52428800000) (d:=160) (dest:=mark1) pos (by decide)
    p0 h0 bad bank1 ⟨R*26214400000,by ring⟩
    ⟨4,by change period (j+25) 5=R*52428800000*4;rw [p1] <;> ring⟩ t1
  have bank2 : BankSound n (R*32768000000) (aperture (R*100) z2) (aperture (R*100) o2) := by
    have raw := @valid2 n (j+2) 2 (2^j*100)
      (by rw [pow_add]; norm_num <;> ring)
      (by change 5*((((2^j*100 : ℕ):ℤ))*102400)^2 ≤ 2*(n:ℤ);
          convert lower using 1 <;> push_cast <;> rw [pow_add] <;> norm_num <;> ring)
      (by change 2*(n:ℤ) ≤ 5*((((2^j*100 : ℕ):ℤ))*102720)^2;
          convert upper using 1 <;> push_cast <;> rw [pow_add] <;> norm_num <;> ring)
    change BankSound n ((((2^j*100 : ℕ):ℤ))*327680000) (aperture (((2^j*100 : ℕ):ℤ)) z2) (aperture (((2^j*100 : ℕ):ℤ)) o2) at raw
    push_cast at raw
    have number : (R*100)*327680000=R*32768000000 := by ring
    rw [←number]; exact raw
  have p2 : period (j+25) 6= R*1048576000000 := by simpa only [show (67108864*5^6:ℤ)=1048576000000 by decide] using localp 6
  have h2 := projected_next (B:=32768000000) (d:=100) (dest:=mark2) pos (by decide)
    p1 h1 bad bank2 ⟨R*16384000000,by ring⟩
    ⟨32,by change period (j+25) 6=R*32768000000*32;rw [p2] <;> ring⟩ t2
  have bank3 : BankSound n (R*40960000000) (aperture (R*125) z3) (aperture (R*125) o3) := by
    have raw := @valid3 n (j+0) 3 (2^j*125)
      (by rw [pow_add]; norm_num <;> ring)
      (by change 5*((((2^j*125 : ℕ):ℤ))*81920)^2 ≤ 2*(n:ℤ);
          convert lower using 1 <;> push_cast <;> rw [pow_add] <;> norm_num <;> ring)
      (by change 2*(n:ℤ) ≤ 5*((((2^j*125 : ℕ):ℤ))*82176)^2;
          convert upper using 1 <;> push_cast <;> rw [pow_add] <;> norm_num <;> ring)
    change BankSound n ((((2^j*125 : ℕ):ℤ))*327680000) (aperture (((2^j*125 : ℕ):ℤ)) z3) (aperture (((2^j*125 : ℕ):ℤ)) o3) at raw
    push_cast at raw
    have number : (R*125)*327680000=R*40960000000 := by ring
    rw [←number]; exact raw
  have p3 : period (j+25) 7= R*5242880000000 := by simpa only [show (67108864*5^7:ℤ)=5242880000000 by decide] using localp 7
  have h3 := projected_next (B:=40960000000) (d:=125) (dest:=mark3) pos (by decide)
    p2 h2 bad bank3 ⟨R*20480000000,by ring⟩
    ⟨128,by change period (j+25) 7=R*40960000000*128;rw [p3] <;> ring⟩ t3
  exact projected_empty h3
end HeptagonalAnnulus.Joined.LaterCells.Uniform
#print axioms HeptagonalAnnulus.Joined.LaterCells.Uniform.every_octave
