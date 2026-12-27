import BergeFulkersonAndCubicMatchingSystems.BfmG18

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

namespace G18

/-- Each case follows a path avoiding the candidate bridge. -/
theorem bridgeless : Maz.Bridgeless graph := by
  intro e f h
  fin_cases e
  · exact (h 17 (by decide)).trans ((h 4 (by decide)).symm.trans ((h 3 (by decide)).symm.trans ((h 2 (by decide)).symm.trans ((h 23 (by decide)).symm.trans ((h 1 (by decide)).symm.trans ((h 20 (by decide)).symm))))))
  · exact (h 18 (by decide)).trans ((h 11 (by decide)).trans ((h 25 (by decide)).trans ((h 6 (by decide)).trans ((h 13 (by decide)).symm.trans ((h 2 (by decide)).symm.trans ((h 23 (by decide)).symm))))))
  · exact (h 21 (by decide)).trans ((h 12 (by decide)).trans ((h 5 (by decide)).symm.trans ((h 8 (by decide)).symm.trans ((h 13 (by decide)).symm))))
  · exact (h 2 (by decide)).symm.trans ((h 21 (by decide)).trans ((h 12 (by decide)).trans ((h 7 (by decide)).trans ((h 14 (by decide)).symm))))
  · exact (h 3 (by decide)).symm.trans ((h 13 (by decide)).trans ((h 8 (by decide)).trans ((h 10 (by decide)).symm.trans ((h 15 (by decide)).symm))))
  · exact (h 8 (by decide)).symm.trans ((h 6 (by decide)).symm.trans ((h 26 (by decide)).trans ((h 9 (by decide)).symm.trans ((h 7 (by decide)).symm))))
  · exact (h 26 (by decide)).trans ((h 9 (by decide)).symm.trans ((h 7 (by decide)).symm.trans ((h 5 (by decide)).symm.trans ((h 8 (by decide)).symm))))
  · exact (h 5 (by decide)).symm.trans ((h 8 (by decide)).symm.trans ((h 6 (by decide)).symm.trans ((h 26 (by decide)).trans ((h 9 (by decide)).symm))))
  · exact (h 6 (by decide)).symm.trans ((h 26 (by decide)).trans ((h 9 (by decide)).symm.trans ((h 7 (by decide)).symm.trans ((h 5 (by decide)).symm))))
  · exact (h 7 (by decide)).symm.trans ((h 5 (by decide)).symm.trans ((h 8 (by decide)).symm.trans ((h 6 (by decide)).symm.trans ((h 26 (by decide))))))
  · exact (h 15 (by decide)).symm.trans ((h 4 (by decide)).symm.trans ((h 3 (by decide)).symm.trans ((h 13 (by decide)).trans ((h 8 (by decide))))))
  · exact (h 19 (by decide)).trans ((h 0 (by decide)).symm.trans ((h 17 (by decide)).trans ((h 4 (by decide)).symm.trans ((h 14 (by decide)).trans ((h 9 (by decide)).trans ((h 24 (by decide))))))))
  · exact (h 21 (by decide)).symm.trans ((h 2 (by decide)).trans ((h 3 (by decide)).trans ((h 14 (by decide)).trans ((h 7 (by decide)).symm))))
  · exact (h 2 (by decide)).symm.trans ((h 21 (by decide)).trans ((h 12 (by decide)).trans ((h 5 (by decide)).symm.trans ((h 8 (by decide)).symm))))
  · exact (h 3 (by decide)).symm.trans ((h 2 (by decide)).symm.trans ((h 21 (by decide)).trans ((h 12 (by decide)).trans ((h 7 (by decide))))))
  · exact (h 17 (by decide)).symm.trans ((h 16 (by decide)).symm)
  · exact (h 15 (by decide)).symm.trans ((h 17 (by decide)).symm)
  · exact (h 16 (by decide)).symm.trans ((h 15 (by decide)).symm)
  · exact (h 20 (by decide)).symm.trans ((h 19 (by decide)).symm)
  · exact (h 18 (by decide)).symm.trans ((h 20 (by decide)).symm)
  · exact (h 19 (by decide)).symm.trans ((h 18 (by decide)).symm)
  · exact (h 23 (by decide)).symm.trans ((h 22 (by decide)).symm)
  · exact (h 21 (by decide)).symm.trans ((h 23 (by decide)).symm)
  · exact (h 22 (by decide)).symm.trans ((h 21 (by decide)).symm)
  · exact (h 26 (by decide)).symm.trans ((h 25 (by decide)).symm)
  · exact (h 24 (by decide)).symm.trans ((h 26 (by decide)).symm)
  · exact (h 25 (by decide)).symm.trans ((h 24 (by decide)).symm)

end G18

end Bfm
