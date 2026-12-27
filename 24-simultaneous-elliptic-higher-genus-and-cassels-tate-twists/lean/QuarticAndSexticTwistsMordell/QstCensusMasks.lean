module

public import QuarticAndSexticTwistsMordell.QstCensusSieve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

def censusMaskSeventeen : ℕ :=
  (2 ^ 8191 - 1) &&&
    (censusExpand 5 7 11 &&&
    (censusExpand 3 5 12 &&&
    (censusExpand 11 455 10 &&&
    (censusExpand 4 7 11 &&&
    (censusExpand 17 125125 9 &&&
    (censusExpand 23 6068317 9 &&&
    (censusExpand 29 104199253 9 &&&
    (censusExpand 19 251103 9 &&&
    (censusExpand 41 1585708044261 8 &&&
    (censusExpand 47 139423262434893 8 &&&
    (censusExpand 43 3963104607983 8 &&&
    (censusExpand 71 1667293308162777219325 7 &&&
    (censusExpand 53 4402316021114351 8)))))))))))))

theorem censusBitsSeventeen :
    censusMaskSeventeen = (2 ^ 0 ||| 2 ^ 2 ||| 2 ^ 6 ||| 2 ^ 41 ||| 2 ^ 50 ||| 2 ^ 5232) := by
  decide +kernel

theorem censusCandidatesSeventeen {n y : ℕ} (hn : n < 8191) (h : y ^ 2 = censusCubic 25 n) :
    n = 0 ∨ n = 2 ∨ n = 6 ∨ n = 41 ∨ n = 50 ∨ n = 5232 := by
  have hbits : censusMaskSeventeen.testBit n = true := by
    simp only [censusMaskSeventeen, Nat.testBit_and, Bool.and_eq_true,
      Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    refine ⟨hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact censusSieve hn h 5 19 7 11 (by decide) (by decide +kernel)
    · exact censusSieve hn h 3 3 5 12 (by decide) (by decide +kernel)
    · exact censusSieve hn h 11 571 455 10 (by decide) (by decide +kernel)
    · exact censusSieve hn h 4 3 7 11 (by decide) (by decide +kernel)
    · exact censusSieve hn h 17 107287 125125 9 (by decide) (by decide +kernel)
    · exact censusSieve hn h 23 340831 6068317 9 (by decide) (by decide +kernel)
    · exact censusSieve hn h 29 332473075 104199253 9 (by decide) (by decide +kernel)
    · exact censusSieve hn h 19 199411 251103 9 (by decide) (by decide +kernel)
    · exact censusSieve hn h 41 1870503675703 1585708044261 8 (by decide) (by decide +kernel)
    · exact censusSieve hn h 47 4626135339999 139423262434893 8 (by decide) (by decide +kernel)
    · exact censusSieve hn h 43 3678700564051 3963104607983 8 (by decide) (by decide +kernel)
    · exact censusSieve hn h 71 20052041432995567487 1667293308162777219325 7 (by decide) (by decide +kernel)
    · exact censusSieve hn h 53 5310023542746835 4402316021114351 8 (by decide) (by decide +kernel)
  rw [censusBitsSeventeen] at hbits
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hbits
  omega

def censusMaskTwentyFour : ℕ :=
  (2 ^ 8191 - 1) &&&
    (censusExpand 9 292 10 &&&
    (censusExpand 5 26 11 &&&
    (censusExpand 16 37265 9 &&&
    (censusExpand 11 1460 10 &&&
    (censusExpand 17 75099 9 &&&
    (censusExpand 13 6118 10 &&&
    (censusExpand 23 8027393 9 &&&
    (censusExpand 29 505196942 9 &&&
    (censusExpand 19 520040 9 &&&
    (censusExpand 43 8575498375472 8 &&&
    (censusExpand 47 116641215519115 8)))))))))))

theorem censusBitsTwentyFour :
    censusMaskTwentyFour = (2 ^ 8 ||| 2 ^ 8156) := by
  decide +kernel

theorem censusCandidatesTwentyFour {n y : ℕ} (hn : n < 8191) (h : y ^ 2 = censusCubic 32 n) :
    n = 8 ∨ n = 8156 := by
  have hbits : censusMaskTwentyFour.testBit n = true := by
    simp only [censusMaskTwentyFour, Nat.testBit_and, Bool.and_eq_true,
      Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    refine ⟨hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact censusSieve hn h 9 147 292 10 (by decide) (by decide +kernel)
    · exact censusSieve hn h 5 19 26 11 (by decide) (by decide +kernel)
    · exact censusSieve hn h 16 531 37265 9 (by decide) (by decide +kernel)
    · exact censusSieve hn h 11 571 1460 10 (by decide) (by decide +kernel)
    · exact censusSieve hn h 17 107287 75099 9 (by decide) (by decide +kernel)
    · exact censusSieve hn h 13 5659 6118 10 (by decide) (by decide +kernel)
    · exact censusSieve hn h 23 340831 8027393 9 (by decide) (by decide +kernel)
    · exact censusSieve hn h 29 332473075 505196942 9 (by decide) (by decide +kernel)
    · exact censusSieve hn h 19 199411 520040 9 (by decide) (by decide +kernel)
    · exact censusSieve hn h 43 3678700564051 8575498375472 8 (by decide) (by decide +kernel)
    · exact censusSieve hn h 47 4626135339999 116641215519115 8 (by decide) (by decide +kernel)
  rw [censusBitsTwentyFour] at hbits
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hbits
  omega

def censusMaskMinusSeven : ℕ :=
  (2 ^ 8191 - 1) &&&
    (censusExpand 9 73 10 &&&
    (censusExpand 13 25 10 &&&
    (censusExpand 5 19 11 &&&
    (censusExpand 7 101 11 &&&
    (censusExpand 11 1811 10 &&&
    (censusExpand 17 30377 9 &&&
    (censusExpand 4 7 11 &&&
    (censusExpand 23 2970521 9 &&&
    (censusExpand 29 434233623 9 &&&
    (censusExpand 37 42627708969 8 &&&
    (censusExpand 59 384612609461365551 8)))))))))))

theorem censusBitsMinusSeven :
    censusMaskMinusSeven = (2 ^ 0 ||| 2 ^ 30) := by
  decide +kernel

theorem censusCandidatesMinusSeven {n y : ℕ} (hn : n < 8191) (h : y ^ 2 = censusCubic 1 n) :
    n = 0 ∨ n = 30 := by
  have hbits : censusMaskMinusSeven.testBit n = true := by
    simp only [censusMaskMinusSeven, Nat.testBit_and, Bool.and_eq_true,
      Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    refine ⟨hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact censusSieve hn h 9 147 73 10 (by decide) (by decide +kernel)
    · exact censusSieve hn h 13 5659 25 10 (by decide) (by decide +kernel)
    · exact censusSieve hn h 5 19 19 11 (by decide) (by decide +kernel)
    · exact censusSieve hn h 7 23 101 11 (by decide) (by decide +kernel)
    · exact censusSieve hn h 11 571 1811 10 (by decide) (by decide +kernel)
    · exact censusSieve hn h 17 107287 30377 9 (by decide) (by decide +kernel)
    · exact censusSieve hn h 4 3 7 11 (by decide) (by decide +kernel)
    · exact censusSieve hn h 23 340831 2970521 9 (by decide) (by decide +kernel)
    · exact censusSieve hn h 29 332473075 434233623 9 (by decide) (by decide +kernel)
    · exact censusSieve hn h 37 96068509339 42627708969 8 (by decide) (by decide +kernel)
    · exact censusSieve hn h 59 156326468341437115 384612609461365551 8 (by decide) (by decide +kernel)
  rw [censusBitsMinusSeven] at hbits
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hbits
  omega

end QuarticAndSexticTwistsMordell
