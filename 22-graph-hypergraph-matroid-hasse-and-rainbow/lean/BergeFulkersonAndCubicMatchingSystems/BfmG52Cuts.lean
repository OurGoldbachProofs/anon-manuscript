import BergeFulkersonAndCubicMatchingSystems.BfmG52

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

namespace G52

/-- Each case follows a path avoiding the candidate bridge. -/
theorem bridgeless : Maz.Bridgeless graph := by
  intro e f h
  fin_cases e
  · exact (h 1 (by decide)).trans ((h 8 (by decide)).trans ((h 10 (by decide)).trans ((h 4 (by decide)).symm)))
  · exact (h 0 (by decide)).trans ((h 4 (by decide)).trans ((h 10 (by decide)).symm.trans ((h 8 (by decide)).symm)))
  · exact (h 0 (by decide)).trans ((h 3 (by decide)).trans ((h 6 (by decide)).trans ((h 28 (by decide)).trans ((h 30 (by decide)).trans ((h 33 (by decide)).trans ((h 54 (by decide)).trans ((h 56 (by decide)))))))))
  · exact (h 4 (by decide)).trans ((h 12 (by decide)).trans ((h 9 (by decide)).symm.trans ((h 5 (by decide)).symm)))
  · exact (h 0 (by decide)).symm.trans ((h 1 (by decide)).trans ((h 8 (by decide)).trans ((h 10 (by decide)))))
  · exact (h 3 (by decide)).symm.trans ((h 4 (by decide)).trans ((h 12 (by decide)).trans ((h 9 (by decide)).symm)))
  · exact (h 3 (by decide)).symm.trans ((h 0 (by decide)).symm.trans ((h 2 (by decide)).trans ((h 56 (by decide)).symm.trans ((h 54 (by decide)).symm.trans ((h 33 (by decide)).symm.trans ((h 30 (by decide)).symm.trans ((h 28 (by decide)).symm)))))))
  · exact (h 8 (by decide)).trans ((h 10 (by decide)).trans ((h 12 (by decide)).trans ((h 9 (by decide)).symm)))
  · exact (h 7 (by decide)).trans ((h 9 (by decide)).trans ((h 12 (by decide)).symm.trans ((h 10 (by decide)).symm)))
  · exact (h 7 (by decide)).symm.trans ((h 8 (by decide)).trans ((h 10 (by decide)).trans ((h 12 (by decide)))))
  · exact (h 8 (by decide)).symm.trans ((h 7 (by decide)).trans ((h 9 (by decide)).trans ((h 12 (by decide)).symm)))
  · exact (h 10 (by decide)).trans ((h 12 (by decide)).trans ((h 13 (by decide)).trans ((h 19 (by decide)).symm.trans ((h 16 (by decide)).symm.trans ((h 14 (by decide)).symm)))))
  · exact (h 4 (by decide)).symm.trans ((h 3 (by decide)).trans ((h 5 (by decide)).trans ((h 9 (by decide)))))
  · exact (h 12 (by decide)).symm.trans ((h 10 (by decide)).symm.trans ((h 11 (by decide)).trans ((h 14 (by decide)).trans ((h 16 (by decide)).trans ((h 19 (by decide)))))))
  · exact (h 15 (by decide)).trans ((h 20 (by decide)).trans ((h 18 (by decide)).symm.trans ((h 16 (by decide)).symm)))
  · exact (h 14 (by decide)).trans ((h 17 (by decide)).trans ((h 23 (by decide)).symm.trans ((h 21 (by decide)).symm)))
  · exact (h 17 (by decide)).trans ((h 25 (by decide)).trans ((h 22 (by decide)).symm.trans ((h 18 (by decide)).symm)))
  · exact (h 14 (by decide)).symm.trans ((h 15 (by decide)).trans ((h 21 (by decide)).trans ((h 23 (by decide)))))
  · exact (h 16 (by decide)).symm.trans ((h 17 (by decide)).trans ((h 25 (by decide)).trans ((h 22 (by decide)).symm)))
  · exact (h 16 (by decide)).symm.trans ((h 14 (by decide)).symm.trans ((h 11 (by decide)).symm.trans ((h 10 (by decide)).trans ((h 12 (by decide)).trans ((h 13 (by decide)))))))
  · exact (h 15 (by decide)).symm.trans ((h 14 (by decide)).trans ((h 16 (by decide)).trans ((h 18 (by decide)))))
  · exact (h 15 (by decide)).symm.trans ((h 14 (by decide)).trans ((h 17 (by decide)).trans ((h 23 (by decide)).symm)))
  · exact (h 20 (by decide)).symm.trans ((h 21 (by decide)).trans ((h 23 (by decide)).trans ((h 25 (by decide)))))
  · exact (h 21 (by decide)).symm.trans ((h 15 (by decide)).symm.trans ((h 14 (by decide)).trans ((h 17 (by decide)))))
  · exact (h 23 (by decide)).trans ((h 25 (by decide)).trans ((h 26 (by decide)).trans ((h 50 (by decide)).trans ((h 51 (by decide)).trans ((h 52 (by decide)).trans ((h 75 (by decide)).trans ((h 76 (by decide)))))))))
  · exact (h 17 (by decide)).symm.trans ((h 16 (by decide)).trans ((h 18 (by decide)).trans ((h 22 (by decide)))))
  · exact (h 25 (by decide)).symm.trans ((h 23 (by decide)).symm.trans ((h 24 (by decide)).trans ((h 76 (by decide)).symm.trans ((h 75 (by decide)).symm.trans ((h 52 (by decide)).symm.trans ((h 51 (by decide)).symm.trans ((h 50 (by decide)).symm)))))))
  · exact (h 13 (by decide)).symm.trans ((h 12 (by decide)).symm.trans ((h 4 (by decide)).symm.trans ((h 0 (by decide)).symm.trans ((h 2 (by decide)).trans ((h 58 (by decide)).trans ((h 61 (by decide)).trans ((h 65 (by decide)).trans ((h 77 (by decide))))))))))
  · exact (h 29 (by decide)).trans ((h 35 (by decide)).trans ((h 37 (by decide)).trans ((h 31 (by decide)).symm)))
  · exact (h 28 (by decide)).trans ((h 31 (by decide)).trans ((h 37 (by decide)).symm.trans ((h 35 (by decide)).symm)))
  · exact (h 31 (by decide)).trans ((h 39 (by decide)).trans ((h 36 (by decide)).symm.trans ((h 32 (by decide)).symm)))
  · exact (h 28 (by decide)).symm.trans ((h 29 (by decide)).trans ((h 35 (by decide)).trans ((h 37 (by decide)))))
  · exact (h 30 (by decide)).symm.trans ((h 31 (by decide)).trans ((h 39 (by decide)).trans ((h 36 (by decide)).symm)))
  · exact (h 30 (by decide)).symm.trans ((h 28 (by decide)).symm.trans ((h 6 (by decide)).symm.trans ((h 3 (by decide)).symm.trans ((h 0 (by decide)).symm.trans ((h 2 (by decide)).trans ((h 56 (by decide)).symm.trans ((h 54 (by decide)).symm)))))))
  · exact (h 35 (by decide)).trans ((h 37 (by decide)).trans ((h 39 (by decide)).trans ((h 36 (by decide)).symm)))
  · exact (h 34 (by decide)).trans ((h 36 (by decide)).trans ((h 39 (by decide)).symm.trans ((h 37 (by decide)).symm)))
  · exact (h 34 (by decide)).symm.trans ((h 35 (by decide)).trans ((h 37 (by decide)).trans ((h 39 (by decide)))))
  · exact (h 35 (by decide)).symm.trans ((h 34 (by decide)).trans ((h 36 (by decide)).trans ((h 39 (by decide)).symm)))
  · exact (h 37 (by decide)).trans ((h 39 (by decide)).trans ((h 40 (by decide)).trans ((h 46 (by decide)).symm.trans ((h 43 (by decide)).symm.trans ((h 41 (by decide)).symm)))))
  · exact (h 31 (by decide)).symm.trans ((h 30 (by decide)).trans ((h 32 (by decide)).trans ((h 36 (by decide)))))
  · exact (h 39 (by decide)).symm.trans ((h 37 (by decide)).symm.trans ((h 38 (by decide)).trans ((h 41 (by decide)).trans ((h 43 (by decide)).trans ((h 46 (by decide)))))))
  · exact (h 42 (by decide)).trans ((h 47 (by decide)).trans ((h 45 (by decide)).symm.trans ((h 43 (by decide)).symm)))
  · exact (h 41 (by decide)).trans ((h 44 (by decide)).trans ((h 50 (by decide)).symm.trans ((h 48 (by decide)).symm)))
  · exact (h 44 (by decide)).trans ((h 51 (by decide)).trans ((h 49 (by decide)).symm.trans ((h 45 (by decide)).symm)))
  · exact (h 41 (by decide)).symm.trans ((h 42 (by decide)).trans ((h 48 (by decide)).trans ((h 50 (by decide)))))
  · exact (h 43 (by decide)).symm.trans ((h 44 (by decide)).trans ((h 51 (by decide)).trans ((h 49 (by decide)).symm)))
  · exact (h 43 (by decide)).symm.trans ((h 41 (by decide)).symm.trans ((h 38 (by decide)).symm.trans ((h 37 (by decide)).trans ((h 39 (by decide)).trans ((h 40 (by decide)))))))
  · exact (h 42 (by decide)).symm.trans ((h 41 (by decide)).trans ((h 43 (by decide)).trans ((h 45 (by decide)))))
  · exact (h 42 (by decide)).symm.trans ((h 41 (by decide)).trans ((h 44 (by decide)).trans ((h 50 (by decide)).symm)))
  · exact (h 47 (by decide)).symm.trans ((h 48 (by decide)).trans ((h 50 (by decide)).trans ((h 51 (by decide)))))
  · exact (h 48 (by decide)).symm.trans ((h 42 (by decide)).symm.trans ((h 41 (by decide)).trans ((h 44 (by decide)))))
  · exact (h 44 (by decide)).symm.trans ((h 43 (by decide)).trans ((h 45 (by decide)).trans ((h 49 (by decide)))))
  · exact (h 51 (by decide)).symm.trans ((h 50 (by decide)).symm.trans ((h 26 (by decide)).symm.trans ((h 25 (by decide)).symm.trans ((h 23 (by decide)).symm.trans ((h 24 (by decide)).trans ((h 76 (by decide)).symm.trans ((h 75 (by decide)).symm)))))))
  · exact (h 40 (by decide)).symm.trans ((h 39 (by decide)).symm.trans ((h 31 (by decide)).symm.trans ((h 28 (by decide)).symm.trans ((h 6 (by decide)).symm.trans ((h 5 (by decide)).trans ((h 9 (by decide)).trans ((h 13 (by decide)).trans ((h 27 (by decide))))))))))
  · exact (h 55 (by decide)).trans ((h 60 (by decide)).trans ((h 62 (by decide)).trans ((h 57 (by decide)).symm)))
  · exact (h 54 (by decide)).trans ((h 57 (by decide)).trans ((h 62 (by decide)).symm.trans ((h 60 (by decide)).symm)))
  · exact (h 57 (by decide)).trans ((h 64 (by decide)).trans ((h 61 (by decide)).symm.trans ((h 58 (by decide)).symm)))
  · exact (h 54 (by decide)).symm.trans ((h 55 (by decide)).trans ((h 60 (by decide)).trans ((h 62 (by decide)))))
  · exact (h 56 (by decide)).symm.trans ((h 57 (by decide)).trans ((h 64 (by decide)).trans ((h 61 (by decide)).symm)))
  · exact (h 60 (by decide)).trans ((h 62 (by decide)).trans ((h 64 (by decide)).trans ((h 61 (by decide)).symm)))
  · exact (h 59 (by decide)).trans ((h 61 (by decide)).trans ((h 64 (by decide)).symm.trans ((h 62 (by decide)).symm)))
  · exact (h 59 (by decide)).symm.trans ((h 60 (by decide)).trans ((h 62 (by decide)).trans ((h 64 (by decide)))))
  · exact (h 60 (by decide)).symm.trans ((h 59 (by decide)).trans ((h 61 (by decide)).trans ((h 64 (by decide)).symm)))
  · exact (h 62 (by decide)).trans ((h 64 (by decide)).trans ((h 65 (by decide)).trans ((h 71 (by decide)).symm.trans ((h 68 (by decide)).symm.trans ((h 66 (by decide)).symm)))))
  · exact (h 57 (by decide)).symm.trans ((h 56 (by decide)).trans ((h 58 (by decide)).trans ((h 61 (by decide)))))
  · exact (h 64 (by decide)).symm.trans ((h 62 (by decide)).symm.trans ((h 63 (by decide)).trans ((h 66 (by decide)).trans ((h 68 (by decide)).trans ((h 71 (by decide)))))))
  · exact (h 67 (by decide)).trans ((h 72 (by decide)).trans ((h 70 (by decide)).symm.trans ((h 68 (by decide)).symm)))
  · exact (h 66 (by decide)).trans ((h 69 (by decide)).trans ((h 75 (by decide)).symm.trans ((h 73 (by decide)).symm)))
  · exact (h 69 (by decide)).trans ((h 76 (by decide)).trans ((h 74 (by decide)).symm.trans ((h 70 (by decide)).symm)))
  · exact (h 66 (by decide)).symm.trans ((h 67 (by decide)).trans ((h 73 (by decide)).trans ((h 75 (by decide)))))
  · exact (h 68 (by decide)).symm.trans ((h 69 (by decide)).trans ((h 76 (by decide)).trans ((h 74 (by decide)).symm)))
  · exact (h 68 (by decide)).symm.trans ((h 66 (by decide)).symm.trans ((h 63 (by decide)).symm.trans ((h 62 (by decide)).trans ((h 64 (by decide)).trans ((h 65 (by decide)))))))
  · exact (h 67 (by decide)).symm.trans ((h 66 (by decide)).trans ((h 68 (by decide)).trans ((h 70 (by decide)))))
  · exact (h 67 (by decide)).symm.trans ((h 66 (by decide)).trans ((h 69 (by decide)).trans ((h 75 (by decide)).symm)))
  · exact (h 72 (by decide)).symm.trans ((h 73 (by decide)).trans ((h 75 (by decide)).trans ((h 76 (by decide)))))
  · exact (h 73 (by decide)).symm.trans ((h 67 (by decide)).symm.trans ((h 66 (by decide)).trans ((h 69 (by decide)))))
  · exact (h 69 (by decide)).symm.trans ((h 68 (by decide)).trans ((h 70 (by decide)).trans ((h 74 (by decide)))))
  · exact (h 65 (by decide)).symm.trans ((h 64 (by decide)).symm.trans ((h 57 (by decide)).symm.trans ((h 54 (by decide)).symm.trans ((h 33 (by decide)).symm.trans ((h 32 (by decide)).trans ((h 36 (by decide)).trans ((h 40 (by decide)).trans ((h 53 (by decide))))))))))

end G52

end Bfm
