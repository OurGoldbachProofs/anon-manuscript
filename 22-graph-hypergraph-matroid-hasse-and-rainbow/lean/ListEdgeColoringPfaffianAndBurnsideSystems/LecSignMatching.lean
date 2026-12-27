import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignLine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Sign


variable {V E : Type} {d : ℕ} {I : Flags E V d} {c : E → Fin d}

def localPerm (h : Proper I c) (v : V) : Equiv.Perm (Fin d) :=
  Equiv.ofBijective _ ⟨h v, Finite.surjective_of_injective (h v)⟩

def positioned (h : Proper I c) : (E × Bool) ≃ (V × Fin d) :=
  I.trans (Equiv.prodCongrRight (localPerm h))

theorem positioned_apply (h : Proper I c) (e : E) (b : Bool) :
    positioned h (e,b) = ((I (e,b)).1, c e) := by
  change ((I (e,b)).1, c (I.symm (I (e,b))).1) = _
  rw [I.symm_apply_apply]

def endpoints (I : Flags E V d) (s : Finset E) (z : ↥s × Bool) : V :=
  (I (z.1,z.2)).1

/-- Exactly one endpoint incidence at each vertex. -/
def Perfect (I : Flags E V d) (s : Finset E) : Prop :=
  Function.Bijective (endpoints I s)

variable [Fintype E]

def fiber (c : E → Fin d) (a : Fin d) : Finset E := Finset.univ.filter (fun e => c e = a)

@[simp] theorem mem_fiber {a : Fin d} {e : E} : e ∈ fiber c a ↔ c e = a := by
  simp [fiber]

theorem perfect_fiber (h : Proper I c) (a : Fin d) : Perfect I (fiber c a) := by
  constructor
  · rintro ⟨⟨e,he⟩,b⟩ ⟨⟨f,hf⟩,u⟩ h'
    change (I (e,b)).1 = (I (f,u)).1 at h'
    have heq : (e,b) = (f,u) := (positioned h).injective (by
      rw [positioned_apply, positioned_apply, h', mem_fiber.mp he, mem_fiber.mp hf])
    cases heq
    rfl
  · intro v
    obtain ⟨⟨e,b⟩,he⟩ := (positioned h).surjective (v,a)
    rw [positioned_apply, Prod.mk.injEq] at he
    exact ⟨(⟨e,mem_fiber.mpr he.2⟩,b), he.1⟩

theorem proper_of_perfect (h : ∀ a, Perfect I (fiber c a)) : Proper I c := by
  intro v i j hij
  let x := I.symm (v,i)
  let y := I.symm (v,j)
  let a := c x.1
  have hx : x.1 ∈ fiber c a := mem_fiber.mpr rfl
  have hy : y.1 ∈ fiber c a := mem_fiber.mpr hij.symm
  have he : ((⟨x.1,hx⟩,x.2) : ↥(fiber c a) × Bool) = (⟨y.1,hy⟩,y.2) := (h a).1 (by
    change (I x).1 = (I y).1
    simp [x,y])
  have he' : x = y := congrArg (fun z : ↥(fiber c a) × Bool => (z.1.val,z.2)) he
  exact (Prod.mk.inj (I.symm.injective he')).2

theorem proper_iff_perfect :
    Proper I c ↔ ∀ a, Perfect I (fiber c a) := ⟨perfect_fiber, proper_of_perfect⟩

variable {B : Type} [Fintype B] (J : (B × Bool) ≃ V)

omit [Fintype E] in
include J in
theorem perfect_card {s : Finset E} (hs : Perfect I s) :
    Fintype.card B = Fintype.card ↥s := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by decide)
  simpa only [Fintype.card_prod, Fintype.card_bool] using
    Fintype.card_congr (J.trans (Equiv.ofBijective _ hs).symm)

def enumerate {s : Finset E} (hs : Perfect I s) : B ≃ ↥s :=
  Fintype.equivOfCardEq (perfect_card J hs)

def factorList (h : Proper I c) (z : Fin d × B) : E :=
  (enumerate J (perfect_fiber h z.1) z.2).val

theorem factorList_color (h : Proper I c) (a : Fin d) (b : B) :
    c (factorList J h (a,b)) = a :=
  mem_fiber.mp (enumerate J (perfect_fiber h a) b).property

theorem factorList_bijective (h : Proper I c) : Function.Bijective (factorList J h) := by
  constructor
  · rintro ⟨a,b⟩ ⟨a',b'⟩ h'
    have ha := congrArg c h'
    rw [factorList_color J h, factorList_color J h] at ha
    subst a'
    exact Prod.ext rfl ((enumerate J (perfect_fiber h a)).injective (Subtype.ext h'))
  · intro e
    let z : ↥(fiber c (c e)) := ⟨e,mem_fiber.mpr rfl⟩
    obtain ⟨b,hb⟩ := (enumerate J (perfect_fiber h (c e))).surjective z
    exact ⟨(c e,b), congrArg Subtype.val hb⟩

def ordering (h : Proper I c) : (Fin d × B) ≃ E :=
  Equiv.ofBijective _ (factorList_bijective J h)

end Lec.Sign

