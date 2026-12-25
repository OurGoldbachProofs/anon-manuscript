import AlgebraicLifting.MixedVolume.RowMaps

/-! # Rank-nullity in one component of the graded quotient -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open Module

variable {K E F : Type} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F]

theorem rank_on (V : Submodule K E) [FiniteDimensional K V] (f : E →ₗ[K] F) :
    finrank K (V.map f) + finrank K (V ⊓ LinearMap.ker f : Submodule K E) = finrank K V := by
  have h := (f.domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,← Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_subtype] at h
  exact h

theorem rank_modulo (V T : Submodule K E) [FiniteDimensional K V] [FiniteDimensional K T]
    (f : E →ₗ[K] E) :
    finrank K (T ⊔ V.map f : Submodule K E) +
      finrank K (V ⊓ T.comap f : Submodule K E) =
      finrank K T + finrank K V := by
  have h := rank_on V (T.mkQ.comp f)
  rw [LinearMap.ker_comp, Submodule.ker_mkQ] at h
  have h' := rank_on (T ⊔ V.map f) T.mkQ
  rw [Submodule.ker_mkQ,inf_eq_right.mpr le_sup_left] at h'
  have e : (T ⊔ V.map f).map T.mkQ = V.map (T.mkQ.comp f) := by
    ext y
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨t,ht,_,⟨x,hx,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hp
      exact ⟨x,hx,by simp [ht]⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨f x,Submodule.mem_sup_right ⟨x,hx,rfl⟩,rfl⟩
  rw [e] at h'
  omega

variable {ι : Type} {P : ι → Poly ι} {W J : Family ι K} {i : ι} {g : MvPolynomial ι K}

def dimension (W J : Family ι K) (n : ι →₀ ℕ) : ℕ :=
  finrank K (W n) - finrank K (J n)

theorem dimension_row (hw : Stable P W) (hj : Stable P J) (hle : J ≤ W)
    (hfin : ∀ n, FiniteDimensional K (W n)) (hg : g ∈ slice K (P i).body)
    {n : ι →₀ ℕ} (h : RegularAt W J i g n) :
    dimension W (addRow W J i g) (n + step i) + dimension W J n =
      dimension W J (n + step i) := by
  have eq : W n ⊓ (J (n + step i)).comap (LinearMap.mulLeft K g) = J n := by
    exact le_antisymm (fun p hp => h p hp.1 hp.2)
      (fun p hp => ⟨hle n hp,hj i g hg n p hp⟩)
  have : FiniteDimensional K (J (n + step i)) := Submodule.finiteDimensional_of_le (hle _)
  have e := rank_modulo (W n) (J (n + step i)) (LinearMap.mulLeft K g)
  rw [eq,← addRow_step] at e
  have h₁ := Submodule.finrank_mono (hle n)
  have h₂ := Submodule.finrank_mono (hw.addRow_le hle hg (n + step i))
  unfold dimension
  omega

theorem dimension_mono (hw : Stable P W) (hj : Stable P J) (hle : J ≤ W)
    (hfin : ∀ n, FiniteDimensional K (W n)) (hg : g ∈ slice K (P i).body)
    {n : ι →₀ ℕ} (h : RegularAt W J i g n) :
    dimension W J n ≤ dimension W J (n + step i) :=
  (Nat.le_add_left _ _).trans_eq (dimension_row hw hj hle hfin hg h)

theorem dimension_lower {S : Type} [Fintype S] {n : ι →₀ ℕ} (hfin : FiniteDimensional K (W n))
    (hle : J ≤ W) (f : MvPolynomial ι K →ₗ[K] (S → K))
    (hs : ∀ b, ∃ p ∈ W n, f p = b) (hz : ∀ p ∈ J n, f p = 0) :
    Fintype.card S ≤ dimension W J n := by
  have he : (W n).map f = ⊤ := eq_top_iff.mpr (fun b _ => hs b)
  have hr := rank_on (W n) f
  rw [he,finrank_top,Module.finrank_pi] at hr
  have hm : J n ≤ W n ⊓ LinearMap.ker f :=
    le_inf (hle n) (fun p hp => LinearMap.mem_ker.mpr (hz p hp))
  have := Submodule.finrank_mono hm
  unfold dimension
  omega

end AlgebraicLifting.MixedVolume
