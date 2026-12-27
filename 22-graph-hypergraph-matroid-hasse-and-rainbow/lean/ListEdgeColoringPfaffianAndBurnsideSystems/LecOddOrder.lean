import ListEdgeColoringPfaffianAndBurnsideSystems.LecPrimeDegree
import ListEdgeColoringPfaffianAndBurnsideSystems.LecInduced

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace OddOrder

variable {d k : ℕ}

abbrev Edge (d : ℕ) := {e : Complete.Edge d // e.val.1 ≠ e.val.2}

def conflict (e f : Edge d) := Sign.adjacent (Complete.flags d) e.val f.val

def incident (i : Fin d) (j : {x // x ≠ i}) : Edge d :=
  ⟨Complete.edge i j.val, by
    have := j.property
    simp only [Complete.edge, min_def, max_def]
    split_ifs <;> omega⟩

theorem inj {c : Edge d → Fin k} (hc : ∀ x y, conflict x y → c x ≠ c y) (i : Fin d) :
    Function.Injective (c ∘ incident i) := by
  intro j l he
  by_contra hn
  apply hc _ _ ⟨?_,some i,j.val,l.val,rfl,rfl⟩ he
  exact fun h => hn (Subtype.ext (Complete.edge_injective i h))

theorem lower (hd : Odd d) (h2 : 2 ≤ d) {c : Edge d → Fin k}
    (hc : ∀ x y, conflict x y → c x ≠ c y) : d ≤ k := by
  by_contra! h
  have size (i : Fin d) : Fintype.card {j // j ≠ i} = d-1 := by
    rw [Fintype.card_subtype_compl (fun j => j = i), Fintype.card_subtype_eq, Fintype.card_fin]
  have hl := Fintype.card_le_of_injective _ (inj hc ⟨0, by omega⟩)
  rw [size,Fintype.card_fin] at hl
  let a : Fin k := ⟨0,by omega⟩
  have surj (i : Fin d) : Function.Surjective (c ∘ incident i) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨inj hc i,by rw [size,Fintype.card_fin]; omega⟩).2
  choose j hj using fun i => surj i a
  have step (i : Fin d) : (j (j i).val).val = i := by
    have swap : incident (j i).val ⟨i,(j i).property.symm⟩ = incident i (j i) :=
      Subtype.ext (Complete.edge_swap _ _)
    apply congrArg Subtype.val
      (show j (j i).val = ⟨i,(j i).property.symm⟩ from inj hc _ ?_)
    rw [hj,Function.comp_apply,swap]
    exact (hj i).symm
  have he : ∑ _ : Fin d, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun i _ => (j i).val) (fun _ _ => by decide)
      (fun i _ _ => (j i).property) (fun _ _ => Finset.mem_univ _) (fun i _ => step i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    ZMod.natCast_eq_zero_iff_even] at he
  exact (Nat.not_even_iff_odd.mpr hd) he

def Thresholds (d k : ℕ) : Prop :=
  (Paintable (@conflict d) (fun _ => k) ↔ d ≤ k) ∧
  (Choosable (@conflict d) (fun _ => k) ↔ d ≤ k) ∧
  ((∃ c : Edge d → Fin k, ∀ x y, conflict x y → c x ≠ c y) ↔ d ≤ k)

theorem delete_vertex (ho : Odd d) (h2 : 2 ≤ d) (h : Complete.Thresholds d k) :
    Thresholds d k := by
  have paint (hk : d ≤ k) : Paintable (@conflict d) (fun _ => k) :=
    Paintable.induce (⟨Subtype.val,Subtype.val_injective⟩ : Edge d ↪ Complete.Edge d) (h.1.mpr hk)
  refine ⟨⟨?_, paint⟩, ⟨?_,fun hk => (paint hk).choosable⟩,
    ⟨fun ⟨_,hc⟩ => lower ho h2 hc, fun hk => (paint hk).color⟩⟩
  · intro hw
    obtain ⟨_,hc⟩ := hw.color
    exact lower ho h2 hc
  intro hw
  obtain ⟨_,hc⟩ := Choosable.color (@hw)
  exact lower ho h2 hc

theorem prime_order (hp : d.Prime) (ho : Odd d) (k : ℕ) : Thresholds d k :=
  delete_vertex ho hp.two_le (prime_degree hp ho k)

end OddOrder

end Lec
