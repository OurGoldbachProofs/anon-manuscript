module
public import QuarticDelPezzoAndKummerBrauerManin.QdpAssembly
public import QuarticDelPezzoAndKummerBrauerManin.QdpSheets
public import QuarticDelPezzoAndKummerBrauerManin.QdpSplitting
public import QuarticDelPezzoAndKummerBrauerManin.QdpWindows
public import QuarticDelPezzoAndKummerBrauerManin.QdpClassRepair
public import QuarticDelPezzoAndKummerBrauerManin.QdpRadical
public import QuarticDelPezzoAndKummerBrauerManin.QdpDuplicate
public import QuarticDelPezzoAndKummerBrauerManin.QdpCover
public import QuarticDelPezzoAndKummerBrauerManin.QdpWitness
public import QuarticDelPezzoAndKummerBrauerManin.QdpAlternating

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

/-- No extension of the evaluation away from the normalized code can remove an obstruction. -/
theorem obstruction_persists {G R : Type} [Group G] [Fintype G] [Field R] [CharP R 2]
    (A : Action G) (t : Slot) (e : Bit →+* R) (b : HOne A →+ Bit)
    (c : HOne A) (hc : b c ≠ 0) {y : Test} (h : Reads A t b y)
    {M : blocks A t → Matrix G G R} (hM : Matches A t e M)
    {Z : (G → R) → (G → R)} (hz : Function.Surjective Z) :
    ¬ Solves A t e y M Z := by
  intro hs
  exact hc ((solve_evaluation A t e h hM hz).mp hs c)

end Qdp
