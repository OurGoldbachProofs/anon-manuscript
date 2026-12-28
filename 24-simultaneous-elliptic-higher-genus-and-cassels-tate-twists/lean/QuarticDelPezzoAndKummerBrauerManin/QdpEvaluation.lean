module
public import QuarticDelPezzoAndKummerBrauerManin.QdpCompression
public import QuarticDelPezzoAndKummerBrauerManin.QdpCohomology

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {G : Type} [Group G] [Fintype G] (A : Action G) (t : Slot)

def Reads (b : HOne A →+ Bit) (y : Word →ₗ[Bit] Bit) : Prop :=
  ∀ a : code A t, y a.val = b (encode A t a)

omit [Fintype G] in
theorem extend_evaluation (b : HOne A →+ Bit) : ∃ y, Reads A t b y := by
  let f : code A t →ₗ[Bit] Bit :=
    { toFun := fun a => b (encode A t a)
      map_add' := fun a d => by simp
      map_smul' := fun c a => by
        rcases (show ∀ x : Bit, x=0 ∨ x=1 by decide) c with e|e <;> simp [e] }
  obtain ⟨y,hy⟩ := f.exists_extend
  exact ⟨y, fun a => LinearMap.congr_fun hy a⟩

theorem measured_zero {b : HOne A →+ Bit} {y : Word →ₗ[Bit] Bit} (h : Reads A t b y) :
    (∀ c, b c = 0) ↔ (∀ a ∈ code A t, y a = 0) := by
  constructor
  · intro hb a ha
    exact (h ⟨a,ha⟩).trans (hb _)
  · intro hy c
    obtain ⟨a,rfl⟩ := encode_surjective A t c
    rw [← h]; exact hy _ a.property

theorem evaluation_iff {b : HOne A →+ Bit} {y : Word →ₗ[Bit] Bit} (h : Reads A t b y) :
    (∀ c, b c = 0) ↔ ∃ g, ∀ a : blocks A t, y a.val = normRow A g a.val :=
  (measured_zero A t h).trans (norm_syndrome A t y)

end Qdp
