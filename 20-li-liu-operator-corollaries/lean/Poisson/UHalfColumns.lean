import Poisson.UHalfProductsMap
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
noncomputable section
namespace Poisson.Events.UHalf

def combineWord (n : ℕ) (a b : ℤ) : ℤ := a+b*((1 <<< n:ℕ):ℤ)
def word (x j : ℕ) : ℤ := ((((x >>> (48*j)) % 2^48:ℕ):ℤ)-2^47)
def part0 (a : ℕ) : ℤ := (combineWord 432 (combineWord 144 (word a 0) (combineWord 144 (word a 1) (word a 2))) (combineWord 144 (word a 3) (combineWord 144 (word a 4) (word a 5))))
def part6 (a : ℕ) : ℤ := (combineWord 1296 (combineWord 1008 (word a 6) (combineWord 144 (word a 7) (word a 8))) (combineWord 288 (combineWord 144 (word a 9) (word a 10)) (combineWord 144 (word a 11) (word a 12))))
def part13 (a : ℕ) : ℤ := (combineWord 432 (combineWord 144 (word a 13) (combineWord 144 (word a 14) (word a 15))) (combineWord 1440 (combineWord 144 (word a 16) (word a 17)) (combineWord 144 (word a 18) (word a 19))))
def part20 (a : ℕ) : ℤ := (combineWord 1728 (combineWord 144 (word a 20) (combineWord 1440 (word a 21) (word a 22))) (combineWord 1728 (combineWord 144 (word a 23) (word a 24)) (combineWord 144 (word a 25) (word a 26))))
def part27 (a : ℕ) : ℤ := (combineWord 11664 (combineWord 11376 (word a 27) (combineWord 144 (word a 28) (word a 29))) (combineWord 288 (combineWord 144 (word a 30) (word a 31)) (combineWord 144 (word a 32) (word a 33))))
def part34 (a : ℕ) : ℤ := (combineWord 432 (combineWord 144 (word a 34) (combineWord 144 (word a 35) (word a 36))) (combineWord 1440 (combineWord 144 (word a 37) (word a 38)) (combineWord 144 (word a 39) (word a 40))))
def part41 (a : ℕ) : ℤ := (combineWord 1728 (combineWord 144 (word a 41) (combineWord 1440 (word a 42) (word a 43))) (combineWord 1728 (combineWord 144 (word a 44) (word a 45)) (combineWord 144 (word a 46) (word a 47))))
def part48 (a : ℕ) : ℤ := (combineWord 432 (combineWord 144 (word a 48) (combineWord 144 (word a 49) (word a 50))) (combineWord 1440 (combineWord 144 (word a 51) (word a 52)) (combineWord 144 (word a 53) (word a 54))))
def part55 (a : ℕ) : ℤ := (combineWord 1728 (combineWord 144 (word a 55) (combineWord 1440 (word a 56) (word a 57))) (combineWord 1728 (combineWord 144 (word a 58) (word a 59)) (combineWord 16992 (word a 60) (word a 61))))
def part62 (a : ℕ) : ℤ := (combineWord 1728 (combineWord 144 (word a 62) (combineWord 144 (word a 63) (word a 64))) (combineWord 20736 (combineWord 144 (word a 65) (word a 66)) (combineWord 31248 (word a 67) (word a 68))))
def part69 (a : ℕ) : ℤ := (combineWord 432 (combineWord 144 (word a 69) (combineWord 144 (word a 70) (word a 71))) (combineWord 1296 (combineWord 144 (word a 72) (word a 73)) (combineWord 144 (word a 74) (word a 75))))
def part76 (a : ℕ) : ℤ := (combineWord 1584 (combineWord 144 (word a 76) (combineWord 144 (word a 77) (word a 78))) (combineWord 288 (combineWord 144 (word a 79) (word a 80)) (combineWord 144 (word a 81) (word a 82))))
def part83 (a : ℕ) : ℤ := (combineWord 1872 (combineWord 144 (word a 83) (combineWord 144 (word a 84) (word a 85))) (combineWord 15264 (combineWord 15120 (word a 86) (word a 87)) (combineWord 144 (word a 88) (word a 89))))
def part90 (a : ℕ) : ℤ := (combineWord 1584 (combineWord 144 (word a 90) (combineWord 1296 (word a 91) (word a 92))) (combineWord 288 (combineWord 144 (word a 93) (word a 94)) (combineWord 1440 (word a 95) (word a 96))))
def part97 (a : ℕ) : ℤ := (combineWord 19008 (combineWord 18720 (word a 97) (combineWord 144 (word a 98) (word a 99))) (combineWord 76176 (combineWord 1584 (word a 100) (word a 101)) (combineWord 144 (word a 102) (word a 103))))
def part104 (a : ℕ) : ℤ := (combineWord 1584 (combineWord 144 (word a 104) (combineWord 144 (word a 105) (word a 106))) (combineWord 288 (combineWord 144 (word a 107) (word a 108)) (combineWord 1584 (word a 109) (word a 110))))
def part111 (a : ℕ) : ℤ := (combineWord 247392 (combineWord 144 (word a 111) (combineWord 98928 (word a 112) (word a 113))) (combineWord 288 (combineWord 144 (word a 114) (word a 115)) (combineWord 144 (word a 116) (word a 117))))
def part118 (a : ℕ) : ℤ := (combineWord 1440 (combineWord 144 (word a 118) (combineWord 1152 (word a 119) (word a 120))) (combineWord 288 (combineWord 144 (word a 121) (word a 122)) (combineWord 144 (word a 123) (word a 124))))
def part125 (a : ℕ) : ℤ := (combineWord 432 (combineWord 144 (word a 125) (combineWord 144 (word a 126) (word a 127))) (combineWord 1584 (combineWord 1440 (word a 128) (word a 129)) (combineWord 16848 (word a 130) (word a 131))))
def part132 (a : ℕ) : ℤ := (combineWord 432 (combineWord 144 (word a 132) (combineWord 144 (word a 133) (word a 134))) (combineWord 1440 (combineWord 1296 (word a 135) (word a 136)) (combineWord 144 (word a 137) (word a 138))))
def part139 (a : ℕ) : ℤ := (combineWord 95328 (combineWord 18864 (word a 139) (combineWord 144 (word a 140) (word a 141))) (combineWord 288 (combineWord 144 (word a 142) (word a 143)) (combineWord 144 (word a 144) (word a 145))))
def part146 (a : ℕ) : ℤ := (combineWord 389808 (combineWord 144 (word a 146) (combineWord 20592 (word a 147) (word a 148))) (combineWord 288 (combineWord 144 (word a 149) (word a 150)) (combineWord 1584 (word a 151) (word a 152))))
def part153 (a : ℕ) : ℤ := (combineWord 432 (combineWord 144 (word a 153) (combineWord 144 (word a 154) (word a 155))) (combineWord 288 (combineWord 144 (word a 156) (word a 157)) (combineWord 1152 (word a 158) (word a 159))))
def part160 (a : ℕ) : ℤ := (combineWord 432 (combineWord 144 (word a 160) (combineWord 144 (word a 161) (word a 162))) (combineWord 1440 (combineWord 1296 (word a 163) (word a 164)) (combineWord 144 (word a 165) (word a 166))))
def part167 (a : ℕ) : ℤ := (combineWord 17280 (combineWord 16992 (word a 167) (combineWord 144 (word a 168) (word a 169))) (combineWord 1584 (combineWord 144 (word a 170) (word a 171)) (combineWord 144 (word a 172) (word a 173))))
def part174 (a : ℕ) : ℤ := (combineWord 76752 (combineWord 76464 (word a 174) (combineWord 144 (word a 175) (word a 176))) (combineWord 391392 (combineWord 1584 (word a 177) (word a 178)) (combineWord 144 (word a 179) (word a 180))))
def part181 (a : ℕ) : ℤ := (combineWord 432 (combineWord 144 (word a 181) (combineWord 144 (word a 182) (word a 183))) (combineWord 1584 (combineWord 1440 (word a 184) (word a 185)) (combineWord 144 (word a 186) (word a 187))))
def part188 (a : ℕ) : ℤ := (combineWord 19008 (combineWord 144 (word a 188) (combineWord 18720 (word a 189) (word a 190))) (combineWord 1728 (combineWord 144 (word a 191) (word a 192)) (combineWord 97200 (word a 193) (word a 194))))
def part195 (a : ℕ) : ℤ := (combineWord 179856 (combineWord 179568 (word a 195) (combineWord 144 (word a 196) (word a 197))) (combineWord 1584 (combineWord 144 (word a 198) (word a 199)) (combineWord 144 (word a 200) (word a 201))))
def part202 (a : ℕ) : ℤ := (combineWord 456480 (combineWord 32544 (word a 202) (combineWord 156816 (word a 203) (word a 204))) (combineWord 288 (combineWord 144 (word a 205) (word a 206)) (combineWord 144 (word a 207) (word a 208))))
def part209 (a : ℕ) : ℤ := (combineWord 1872 (combineWord 144 (word a 209) (combineWord 144 (word a 210) (word a 211))) (combineWord 19008 (combineWord 18864 (word a 212) (word a 213)) (combineWord 98928 (word a 214) (word a 215))))
def part216 (a : ℕ) : ℤ := (combineWord 1872 (combineWord 144 (word a 216) (combineWord 144 (word a 217) (word a 218))) (combineWord 328896 (combineWord 328752 (word a 219) (word a 220)) (combineWord 151200 (word a 221) (word a 222))))
def scatter (a : ℕ) : ℤ := (combineWord 265968 (combineWord 47376 (combineWord 11232 (combineWord 3744 (combineWord 864 (part0 a) (part6 a)) (combineWord 2160 (part13 a) (part20 a))) (combineWord 15408 (combineWord 13248 (part27 a) (part34 a)) (combineWord 18576 (part41 a) (part48 a)))) (combineWord 79920 (combineWord 74448 (combineWord 20592 (part55 a) (part62 a)) (combineWord 2016 (part69 a) (part76 a))) (combineWord 20880 (combineWord 17424 (part83 a) (part90 a)) (combineWord 95472 (part97 a) (part104 a))))) (combineWord 948672 (combineWord 273744 (combineWord 251136 (combineWord 247968 (part111 a) (part118 a)) (combineWord 19008 (part125 a) (part132 a))) (combineWord 669312 (combineWord 97200 (part139 a) (part146 a)) (combineWord 2016 (part153 a) (part160 a)))) (combineWord 968688 (combineWord 846864 (combineWord 39600 (part167 a) (part174 a)) (combineWord 3744 (part181 a) (part188 a))) (combineWord 660528 (combineWord 202176 (part195 a) (part202 a)) (combineWord 593856 (part209 a) (part216 a))))))
def checkPage (rs cs : List ℕ) (n : ℕ) : Bool :=
  decide (rs.length = n ∧ cs.length = 187 ∧
    (rs.map fun a => (scatter a)^2).sum = packed 144 digits cs)

end Poisson.Events.UHalf
