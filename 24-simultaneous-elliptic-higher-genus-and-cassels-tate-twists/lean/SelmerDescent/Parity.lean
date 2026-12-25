import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Parity
open Module LinearMap
noncomputable section
local notation "k" => ZMod 2
variable {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

structure Polar (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V] where
  n : ℕ
  dim : finrank k V = 2 * n
  B : LinearMap.BilinForm k V
  nd : B.Nondegenerate
  Q : V → k
  add : ∀ x y, Q (x+y) = Q x + Q y + B x y

variable (P : Polar V) {X Y Z K : Submodule k V}

def Full (X : Submodule k V) : Prop := finrank k X = P.n ∧ ∀ x ∈ X, P.Q x = 0

lemma perp (h : Full P X) : P.B.orthogonal X = X := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro x hx
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro y hy
    simpa [h.2 x hx,h.2 y hy,h.2 _ (X.add_mem hy hx)] using (P.add y x).symm
  · rw [LinearMap.BilinForm.finrank_orthogonal P.nd, h.1, P.dim]
    omega

lemma symm (x y : V) : P.B x y = P.B y x := by
  have h := P.add x y
  rw [add_comm x y,P.add, add_comm (P.Q y)] at h
  exact (add_left_cancel h).symm

/-- Intersection dimension before passing to the orthogonal quotient. -/
theorem reduction (h : Full P X) (K : Submodule k V) :
    finrank k ↥(X ⊓ P.B.orthogonal K) + finrank k K =
      P.n + finrank k ↥(X ⊓ K) := by
  have eq : P.B.orthogonal (X ⊔ K) = X ⊓ P.B.orthogonal K := by
    conv_rhs => lhs; rw [← perp P h]
    ext z
    simp only [Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro hz
      exact ⟨fun x hx => hz x ((show X ≤ X ⊔ K from le_sup_left) hx),
        fun x hx => hz x ((show K ≤ X ⊔ K from le_sup_right) hx)⟩
    · rintro ⟨a,b⟩ x hx
      obtain ⟨y,hy,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
      simp [a _ hy,b _ hw]
  rw [← eq, LinearMap.BilinForm.finrank_orthogonal P.nd]
  have hd := Submodule.finrank_sup_add_finrank_inf_eq X K
  have hn := (X ⊔ K).finrank_le
  rw [h.1] at hd
  have := P.dim
  omega

lemma hyperplane (S : Submodule k V) (f : V →ₗ[k] k) (hf : ¬ S ≤ ker f) :
    finrank k ↥(S ⊓ ker f) + 1 = finrank k S := by
  have he : (S ⊓ ker f) < S := lt_of_le_not_ge inf_le_left
    (fun h => hf (h.trans inf_le_right))
  have h := Submodule.finrank_lt_finrank_of_lt he
  have a := Submodule.finrank_sup_add_finrank_inf_eq S (ker f)
  have b := (S ⊔ ker f).finrank_le
  have c := f.finrank_range_add_finrank_ker
  have d := (range f).finrank_le
  rw [finrank_self] at d
  omega

/-- The two singular endpoints obtained by replacing one direction. -/
def step (Y : Submodule k V) (z : V) := (Y ⊓ ker (P.B z)) ⊔ k ∙ z

lemma step_full (hy : Full P Y) {z : V} (hz : P.Q z = 0) (out : z ∉ Y) :
    Full P (step P Y z) ∧ finrank k ↥(Y ⊓ ker (P.B z)) + 1 = P.n := by
  have hn : ¬ Y ≤ ker (P.B z) := by
    intro e
    apply out
    rw [← perp P hy]
    exact LinearMap.BilinForm.mem_orthogonal_iff.mpr
      fun y h => (symm P _ _).trans (e h)
  have d := (hyperplane Y _ hn).trans hy.1
  refine ⟨⟨(Submodule.finrank_sup_span_singleton (show z ∉ Y ⊓ ker (P.B z) from
    fun h => out h.1)).trans d,?_⟩,d⟩
  intro x hx
  obtain ⟨y,hy',w,hw,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
  have h : P.B y z = 0 := (symm P _ _).trans hy'.2
  rcases (by decide : ∀ a : k, a = 0 ∨ a = 1) a with e|e <;>
    simp [e,P.add,hy.2 _ hy'.1,h,hz]

lemma toggle (hx : Full P X) (hy : Full P Y) {z : V} (hz : P.Q z = 0) (out : z ∉ Y) :
    finrank k ↥(X ⊓ Y) + finrank k ↥(X ⊓ step P Y z) =
      2 * finrank k ↥(X ⊓ (Y ⊓ ker (P.B z))) + 1 := by
  let D := Y ⊓ ker (P.B z)
  let W := step P Y z
  let U := X ⊓ P.B.orthogonal D
  have hs := step_full P hy hz out
  have hd : finrank k U = finrank k ↥(X ⊓ D) + 1 := by
    have h := reduction P hx D
    have e : finrank k D + 1 = P.n := hs.2
    unfold U
    omega
  have yd : D ≤ Y := inf_le_left
  have wd : D ≤ W := le_sup_left
  have upper (T : Submodule k V) (ht : Full P T) (h : D ≤ T) : X ⊓ T ≤ U :=
    inf_le_inf_left _ ((perp P ht) ▸ LinearMap.BilinForm.orthogonal_le (B := P.B) h :
      T ≤ P.B.orthogonal D)
  have e : P.B.orthogonal D = Y ⊔ k ∙ z := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · apply sup_le
      · exact le_trans (ge_of_eq (perp P hy)) (LinearMap.BilinForm.orthogonal_le yd)
      · rw [Submodule.span_singleton_le_iff_mem,LinearMap.BilinForm.mem_orthogonal_iff]
        exact fun y h => (symm P y z).trans h.2
    · rw [Submodule.finrank_sup_span_singleton out, hy.1,
        LinearMap.BilinForm.finrank_orthogonal P.nd, P.dim]
      have : finrank k D + 1 = P.n := hs.2
      omega
  have hu : X ⊓ D < U := lt_of_le_of_ne
    ((inf_le_inf_left _ yd).trans (upper Y hy yd))
    (fun h => by rw [h] at hd; omega)
  obtain ⟨x,hx',ho⟩ : ∃ x ∈ U, x ∉ X ⊓ D := by
    by_contra! h
    exact hu.not_ge (fun x hx' => h x hx')
  have row : x ∈ Y ∨ x ∈ W := by
    obtain ⟨y,hy',w,hw,rfl⟩ := Submodule.mem_sup.mp (e ▸ hx'.2 : x ∈ Y ⊔ k ∙ z)
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rcases (by decide : ∀ a : k, a = 0 ∨ a = 1) a with rfl|rfl
    · exact .inl (by simpa)
    · right
      rw [one_smul] at hx' ⊢
      have h : P.B y z = 0 := by
        simpa [hy.2 _ hy',hz] using (P.add y z).symm.trans (hx.2 _ hx'.1)
      exact Submodule.mem_sup.mpr ⟨y,⟨hy',(symm P _ _).trans h⟩,z,
        Submodule.subset_span (Set.mem_singleton z),rfl⟩
  have mx := Submodule.finrank_sup_add_finrank_inf_eq (X ⊓ Y) (X ⊓ W)
  have ee : Y ⊓ W = D := by
    apply le_antisymm _ (le_inf yd wd)
    intro y h
    have zm : z ∈ W := (show k ∙ z ≤ W from le_sup_right)
      (Submodule.subset_span (Set.mem_singleton z))
    exact ⟨h.1,LinearMap.BilinForm.mem_orthogonal_iff.mp
      (show y ∈ P.B.orthogonal W by rw [perp P hs.1]; exact h.2) z zm⟩
  have em : (X ⊓ Y) ⊓ (X ⊓ W) = X ⊓ D := by
    rw [← ee]
    ext v
    simp only [Submodule.mem_inf]
    tauto
  have lt : X ⊓ D < (X ⊓ Y) ⊔ (X ⊓ W) := by
    apply lt_of_le_not_ge ((inf_le_inf_left _ yd).trans le_sup_left)
    intro h
    apply ho
    apply h
    exact row.elim (fun y => (show X ⊓ Y ≤ _ ⊔ (X ⊓ W) from le_sup_left) ⟨hx'.1,y⟩)
      (fun w => (show X ⊓ W ≤ (X ⊓ Y) ⊔ _ from le_sup_right) ⟨hx'.1,w⟩)
  rw [em] at mx
  have ml := Submodule.finrank_lt_finrank_of_lt lt
  have mh := Submodule.finrank_mono (sup_le (upper Y hy yd) (upper W hs.1 wd))
  change finrank k ↥(X ⊓ Y) + finrank k ↥(X ⊓ W) = 2 * finrank k ↥(X ⊓ D) + 1
  omega

theorem parity {Y : Submodule k V} (hx : Full P X) (hy : Full P Y) (hz : Full P Z) :
    (finrank k ↥(X ⊓ Y) + finrank k ↥(X ⊓ Z) + finrank k ↥(Y ⊓ Z)) % 2 = P.n % 2 := by
  by_cases h : Z ≤ Y
  · have e := Submodule.eq_of_le_of_finrank_eq h (hz.1.trans hy.1.symm)
    rw [e,inf_idem,hy.1]
    omega
  obtain ⟨z,hz',ho⟩ : ∃ z ∈ Z, z ∉ Y := by
    by_contra! h'
    exact h (fun z h => h' z h)
  have hs := (step_full P hy (hz.2 _ hz') ho).1
  have gt : Y ⊓ Z < step P Y z ⊓ Z := by
    apply lt_of_le_not_ge
    · refine le_inf ?_ inf_le_right
      apply le_trans _ (show Y ⊓ ker (P.B z) ≤ step P Y z from le_sup_left)
      refine le_inf inf_le_left ?_
      intro x e
      exact LinearMap.BilinForm.mem_orthogonal_iff.mp
        (show x ∈ P.B.orthogonal Z by rw [perp P hz]; exact e.2) z hz'
    · intro e
      exact ho (e ⟨(show k ∙ z ≤ step P Y z from le_sup_right)
        (Submodule.subset_span (Set.mem_singleton z)),hz'⟩).1
  have ih := parity hx hs hz
  have a := toggle P hx hy (hz.2 _ hz') ho
  have b := toggle P hz hy (hz.2 _ hz') ho
  rw [inf_comm Z Y,inf_comm Z (step P Y z)] at b
  omega
termination_by P.n - finrank k ↥(Y ⊓ Z)
decreasing_by
  have a := Submodule.finrank_lt_finrank_of_lt gt
  have b := Submodule.finrank_mono (show step P Y z ⊓ Z ≤ Z from inf_le_right)
  rw [hz.1] at b
  omega

end
end SelmerDescent.Parity
