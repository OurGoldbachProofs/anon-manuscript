import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignFactorization

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Sign


variable {V E : Type} {d : ℕ} {I : Flags E V d} [DecidableEq E]

def Partitions (S : Finset (Matching I)) : Prop :=
  S.card = d ∧ ∀ e, ∃! m : ↥S, e ∈ m.val.val

abbrev Factors (I : Flags E V d) := {S : Finset (Matching I) // Partitions S}

abbrev Labels (I : Flags E V d) := Σ S : Factors I, Fin d ≃ ↥S.val

def flatten (z : Labels I) : Decomposition I := by
  refine ⟨fun a => (z.2 a).val, fun e => ?_⟩
  obtain ⟨m,hm,hu⟩ := z.1.property.2 e
  refine ⟨z.2.symm m, ?_, fun a ha => ?_⟩
  · simpa using hm
  · apply z.2.injective
    rw [z.2.apply_symm_apply]
    exact hu _ ha

theorem flat_range (z : Labels I) : Finset.univ.image (flatten z).val = z.1.val := by
  ext m
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    exact (z.2 a).property
  · intro h
    obtain ⟨a,ha⟩ := z.2.surjective ⟨m,h⟩
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,congrArg Subtype.val ha⟩

theorem flat_inj : Function.Injective (flatten (I := I)) := by
  rintro ⟨S,f⟩ ⟨T,g⟩ h
  have he : S = T := Subtype.ext (by
    change (Sigma.fst (⟨S,f⟩ : Labels I)).val = (Sigma.fst (⟨T,g⟩ : Labels I)).val
    rw [← flat_range, ← flat_range, h])
  subst T
  have hf : f = g := Equiv.ext fun a => Subtype.ext (congrFun (congrArg Subtype.val h) a)
  cases hf
  rfl

variable [Nonempty V]

def spread (f : Decomposition I) : Fin d ≃ ↥(Finset.univ.image f.val) := by
  refine Equiv.ofBijective (fun a => ⟨f.val a, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    ⟨fun _ _ h => decomposition_inj f (congrArg Subtype.val h), ?_⟩
  rintro ⟨m,hm⟩
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hm
  exact ⟨a,Subtype.ext ha⟩

theorem partition_range (f : Decomposition I) : Partitions (Finset.univ.image f.val) := by
  refine ⟨by rw [Finset.card_image_of_injective _ (decomposition_inj f),
    Finset.card_univ, Fintype.card_fin], fun e => ?_⟩
  obtain ⟨a,ha,hu⟩ := f.property e
  refine ⟨spread f a, ha, fun m hm => ?_⟩
  obtain ⟨b,rfl⟩ := (spread f).surjective m
  exact congrArg (spread f) (hu b hm)

def labelsEquiv (I : Flags E V d) : Labels I ≃ Decomposition I :=
  Equiv.ofBijective flatten ⟨flat_inj,fun f => ⟨⟨⟨_,partition_range f⟩,spread f⟩,rfl⟩⟩

variable [Fintype E]

instance factorsFinite (I : Flags E V d) : Fintype (Factors I) :=
  Fintype.ofFinite _

omit [Nonempty V] [Fintype E] in
theorem labels_card (S : Factors I) : Fintype.card (Fin d ≃ ↥S.val) = d.factorial := by
  have h : Fintype.card (Fin d) = Fintype.card ↥S.val := by
    rw [Fintype.card_fin, Fintype.card_coe, S.property.1]
  rw [Fintype.card_equiv (Fintype.equivOfCardEq h), Fintype.card_fin]

theorem sum_labels {R : Type} [CommSemiring R] (w : Matching I → R) :
    (∑ f : Decomposition I, ∏ a, w (f.val a)) =
      (d.factorial : R) * ∑ S : Factors I, ∏ m ∈ S.val, w m := by
  rw [← Equiv.sum_comp (labelsEquiv I) (fun f => ∏ a, w (f.val a)),
    Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  calc
    _ = ∑ _ : Fin d ≃ ↥S.val, ∏ m ∈ S.val, w m := by
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [Finset.prod_subtype S.val (p := fun m => m ∈ S.val) (fun _ => Iff.rfl) w]
      exact η.prod_comp (fun m => w m.val)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, labels_card, nsmul_eq_mul]

end Lec.Sign

