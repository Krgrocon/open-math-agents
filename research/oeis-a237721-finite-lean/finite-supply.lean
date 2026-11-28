import QuarticPrimeCounts.WheelBundle.Cover00
import QuarticPrimeCounts.WheelBundle.Cover01
import QuarticPrimeCounts.WheelBundle.Cover02
import QuarticPrimeCounts.WheelBundle.Cover03
import QuarticPrimeCounts.WheelBundle.Cover04
import QuarticPrimeCounts.WheelBundle.Cover05
import QuarticPrimeCounts.WheelBundle.Cover06
import QuarticPrimeCounts.WheelBundle.Cover07


namespace A237721Net.Cover

private theorem join_0001_0002 : Covers 1969428298 47834000708 := covers_join block01 block02
private theorem join_0000_0002 : Covers 131072 47834000708 := covers_join block00 join_0001_0002
private theorem join_0003_0004 : Covers 47834000708 214634055178 := covers_join block03 block04
private theorem join_0005_0006 : Covers 214634055178 578707636042 := covers_join block05 block06
private theorem join_0003_0006 : Covers 47834000708 578707636042 := covers_join join_0003_0004 join_0005_0006
private theorem join_0000_0006 : Covers 131072 578707636042 := covers_join join_0000_0002 join_0003_0006
private theorem join_0008_0009 : Covers 858473960420 1660894336276 := covers_join block08 block09
private theorem join_0007_0009 : Covers 578707636042 1660894336276 := covers_join block07 join_0008_0009
private theorem join_0010_0011 : Covers 1660894336276 2850369914882 := covers_join block10 block11
private theorem join_0012_0013 : Covers 2850369914882 4499640025090 := covers_join block12 block13
private theorem join_0010_0013 : Covers 1660894336276 4499640025090 := covers_join join_0010_0011 join_0012_0013
private theorem join_0007_0013 : Covers 578707636042 4499640025090 := covers_join join_0007_0009 join_0010_0013
private theorem join_0000_0013 : Covers 131072 4499640025090 := covers_join join_0000_0006 join_0007_0013
private theorem join_0015_0016 : Covers 5520854039042 8006808270916 := covers_join block15 block16
private theorem join_0014_0016 : Covers 4499640025090 8006808270916 := covers_join block14 join_0015_0016
private theorem join_0017_0018 : Covers 8006808270916 11139587162626 := covers_join block17 block18
private theorem join_0019_0020 : Covers 11139587162626 14996469774532 := covers_join block19 block20
private theorem join_0017_0020 : Covers 8006808270916 14996469774532 := covers_join join_0017_0018 join_0019_0020
private theorem join_0014_0020 : Covers 4499640025090 14996469774532 := covers_join join_0014_0016 join_0017_0020
private theorem join_0022_0023 : Covers 17218649193482 22300841305780 := covers_join block22 block23
private theorem join_0021_0023 : Covers 14996469774532 22300841305780 := covers_join block21 join_0022_0023
private theorem join_0024_0025 : Covers 22300841305780 28297248562532 := covers_join block24 block25
private theorem join_0026_0027 : Covers 28297248562532 35281237614116 := covers_join block26 block27
private theorem join_0024_0027 : Covers 22300841305780 35281237614116 := covers_join join_0024_0025 join_0026_0027
private theorem join_0021_0027 : Covers 14996469774532 35281237614116 := covers_join join_0021_0023 join_0024_0027
private theorem join_0014_0027 : Covers 4499640025090 35281237614116 := covers_join join_0014_0020 join_0021_0027
private theorem join_0000_0027 : Covers 131072 35281237614116 := covers_join join_0000_0013 join_0014_0027
private theorem join_0029_0030 : Covers 39167819389514 47776256117282 := covers_join block29 block30
private theorem join_0028_0030 : Covers 35281237614116 47776256117282 := covers_join block28 join_0029_0030
private theorem join_0031_0032 : Covers 47776256117282 57554272526852 := covers_join block31 block32
private theorem join_0033_0034 : Covers 57554272526852 68578135502228 := covers_join block33 block34
private theorem join_0031_0034 : Covers 47776256117282 68578135502228 := covers_join join_0031_0032 join_0033_0034
private theorem join_0028_0034 : Covers 35281237614116 68578135502228 := covers_join join_0028_0030 join_0031_0034
private theorem join_0036_0037 : Covers 74580677021986 87628043682340 := covers_join block36 block37
private theorem join_0035_0037 : Covers 68578135502228 87628043682340 := covers_join block35 join_0036_0037
private theorem join_0038_0039 : Covers 87628043682340 102110300494410 := covers_join block38 block39
private theorem join_0040_0041 : Covers 102110300494410 118098196752650 := covers_join block40 block41
private theorem join_0038_0041 : Covers 87628043682340 118098196752650 := covers_join join_0038_0039 join_0040_0041
private theorem join_0035_0041 : Covers 68578135502228 118098196752650 := covers_join join_0035_0037 join_0038_0041
private theorem join_0028_0041 : Covers 35281237614116 118098196752650 := covers_join join_0028_0034 join_0035_0041
private theorem join_0043_0044 : Covers 126681021264386 145082553586132 := covers_join block43 block44
private theorem join_0042_0044 : Covers 118098196752650 145082553586132 := covers_join block42 join_0043_0044
private theorem join_0045_0046 : Covers 145082553586132 165196315367626 := covers_join block45 block46
private theorem join_0047_0048 : Covers 165196315367626 187068866736674 := covers_join block47 block48
private theorem join_0045_0048 : Covers 145082553586132 187068866736674 := covers_join join_0045_0046 join_0047_0048
private theorem join_0042_0048 : Covers 118098196752650 187068866736674 := covers_join join_0042_0044 join_0045_0048
private theorem join_0049_0050 : Covers 187068866736674 210795587001620 := covers_join block49 block50
private theorem join_0051_0052 : Covers 210795587001620 236430481176452 := covers_join block51 block52
private theorem join_0049_0052 : Covers 187068866736674 236430481176452 := covers_join join_0049_0050 join_0051_0052
private theorem join_0053_0054 : Covers 236430481176452 264095662405666 := covers_join block53 block54
private theorem join_0055_0056 : Covers 264095662405666 281475001129610 := covers_join block55 block56
private theorem join_0053_0056 : Covers 236430481176452 281475001129610 := covers_join join_0053_0054 join_0055_0056
private theorem join_0049_0056 : Covers 187068866736674 281475001129610 := covers_join join_0049_0052 join_0053_0056
private theorem join_0042_0056 : Covers 118098196752650 281475001129610 := covers_join join_0042_0048 join_0049_0056
private theorem join_0028_0056 : Covers 35281237614116 281475001129610 := covers_join join_0028_0041 join_0042_0056
private theorem join_0000_0056 : Covers 131072 281475001129610 := covers_join join_0000_0027 join_0028_0056

theorem finite_supply (R : ℕ) (lo : 131072 ≤ R) (hi : R ≤ 281474976972799) :
    ∃ b p q : ℕ, 9*b^3 ≤ R ∧ p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ R ∧ R ≤ p+2*b^2 :=
  join_0000_0056 R lo (by omega)

end A237721Net.Cover


#print axioms A237721Net.Cover.finite_supply
