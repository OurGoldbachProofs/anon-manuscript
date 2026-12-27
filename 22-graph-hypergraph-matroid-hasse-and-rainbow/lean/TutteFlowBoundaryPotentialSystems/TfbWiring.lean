import TutteFlowBoundaryPotentialSystems.TfbPetersen

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

variable {I V E A : Type}

def wiring (G : Network V E) (π : E → Equiv.Perm I) : Network (I × V) (I × E) where
  src e := (e.1, G.src e.2)
  tgt e := (π e.2 e.1, G.tgt e.2)

section Rows

variable [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq V] [AddCommGroup A]

theorem wiring_rows (G : Network V E) (π : E → Equiv.Perm I) (f : I × E → A) (i : I) (v : V) :
    boundary (wiring G π) f (i,v) =
      ∑ e, ((if G.src e = v then f (i,e) else 0) -
        (if G.tgt e = v then f ((π e).symm i,e) else 0)) := by
  rw [boundary_apply, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [wiring, Prod.mk.injEq, ← Equiv.eq_symm_apply, ite_and, Finset.sum_sub_distrib]
  simp

theorem wiring_lift (G : Network V E) (π : E → Equiv.Perm I) (f : E → A)
    (i : I) (v : V) :
    boundary (wiring G π) (fun e => f e.2) (i,v) = boundary G f v := by
  rw [wiring_rows, boundary_apply]

theorem wiring_integer (G : Network V E) (π : E → Equiv.Perm I) {k : ℕ}
    (h : IntegerFlow G k) : IntegerFlow (wiring G π) k := by
  obtain ⟨f,ns,hf⟩ := h
  refine ⟨fun e => f e.2, fun e => ns e.2, ?_⟩
  funext x
  obtain ⟨i,v⟩ := x
  rw [wiring_lift, hf]
  rfl

end Rows

def seam [DecidableEq E] (a : E) (σ : Equiv.Perm I) (e : E) : Equiv.Perm I :=
  if e = a then σ else Equiv.refl I

section Seam

variable [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  [AddCommGroup A]

theorem seam_restrict (G : Network V E) (a : E) (σ : Equiv.Perm I) (f : I × E → A)
    (h : boundary (wiring G (seam a σ)) f = 0) (i : I) :
    boundary G (fun e => f (i,e)) = 0 := by
  let g : E → A := fun e => f (i,e)
  have hz (v : V) (ne : v ≠ G.tgt a) : boundary G g v = 0 := by
    have row := congrFun h (i,v)
    rw [wiring_rows] at row
    change (∑ e, ((if G.src e = v then f (i,e) else 0) -
      (if G.tgt e = v then f ((seam a σ e).symm i,e) else 0))) = 0 at row
    rw [boundary_apply]
    refine Eq.trans ?_ row
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e = a
    · subst e
      simp [g, Ne.symm ne]
    · simp [g, seam, he]
  have sum : (∑ v, boundary G g v) = boundary G g (G.tgt a) := by
    apply Finset.sum_eq_single (G.tgt a)
    · exact fun v _ ne => hz v ne
    · simp
  rw [boundary_total] at sum
  funext v
  by_cases he : v = G.tgt a
  · subst v
    exact sum.symm
  · exact hz v he

theorem seam_integer_iff [Nonempty I] (G : Network V E) (a : E) (σ : Equiv.Perm I) (k : ℕ) :
    IntegerFlow (wiring G (seam a σ)) k ↔ IntegerFlow G k := by
  constructor
  · rintro ⟨f,n,h⟩
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨fun e => f (i,e), fun e => n (i,e), seam_restrict G a σ f h i⟩
  · exact wiring_integer G _

end Seam

def petRing (σ : Equiv.Perm I) := wiring petersen (seam 10 σ)

theorem ring_exact_five [Fintype I] [DecidableEq I] [Nonempty I] (σ : Equiv.Perm I) :
    IntegerFlow (petRing σ) 5 ∧ ¬ IntegerFlow (petRing σ) 4 := by
  unfold petRing
  rw [seam_integer_iff, seam_integer_iff]
  exact ⟨petersen_five_flow, petersen_no_four_flow⟩

theorem ring_no_klein [Fintype I] [DecidableEq I] [Nonempty I] (σ : Equiv.Perm I) :
    ¬HasFlow (petRing σ) (ZMod 2 × ZMod 2) := by
  rw [tutte_equivalence (A := ZMod 2 × ZMod 2) (k := 4) _ (by
    rw [Fintype.card_prod, ZMod.card])]
  exact (ring_exact_five σ).2

end Tfb
