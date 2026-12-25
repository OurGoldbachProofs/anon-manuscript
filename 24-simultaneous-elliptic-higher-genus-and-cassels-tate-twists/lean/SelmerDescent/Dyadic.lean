import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Dyadic
open Module LinearMap
noncomputable section
local notation "k" => ZMod 2
variable {X Y : Type} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  (L M : Submodule k (X × Y))

def base := L.map (LinearMap.fst k X Y)
def vertical := L.comap (inr k X Y)

lemma mem_base (x : X) : x ∈ base L ↔ ∃ y, (x,y) ∈ L := by
  constructor
  · rintro ⟨⟨u,v⟩,h,rfl⟩
    exact ⟨v,h⟩
  · rintro ⟨y,h⟩
    exact ⟨(x,y),h,rfl⟩

lemma mem_vertical (y : Y) : y ∈ vertical L ↔ (0,y) ∈ L := Iff.rfl

def projection := (LinearMap.fst k X Y).comp L.subtype

lemma projection_range : range (projection L) = base L := by
  rw [projection, range_comp, Submodule.range_subtype]
  rfl

def verticalEquiv : vertical L ≃ₗ[k] ker (projection L) where
  toFun y := ⟨⟨(0,y.val),y.property⟩,rfl⟩
  invFun x := ⟨x.val.val.2, by
    rw [mem_vertical, ← show x.val.val.1 = 0 from x.property]
    exact x.val.property⟩
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (show (0:X) = x.val.val.1 from (show x.val.val.1 = 0 from x.property).symm) rfl
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

theorem dimension [FiniteDimensional k X] [FiniteDimensional k Y] :
    finrank k (base L) + finrank k (vertical L) = finrank k L := by
  rw [← projection_range, (verticalEquiv L).finrank_eq]
  exact finrank_range_add_finrank_ker _

def Lift (f : X →ₗ[k] Y) : Prop := ∀ x ∈ base L, (x,f x) ∈ L

theorem has_lift : ∃ f, Lift L f := by
  let P := (projection L).range
  have hs : (projection L).rangeRestrict.range = ⊤ := by
    apply range_eq_top.mpr
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨i,hi⟩ := (projection L).rangeRestrict.exists_rightInverse_of_surjective hs
  obtain ⟨r,hr⟩ := P.subtype.exists_leftInverse_of_injective P.ker_subtype
  refine ⟨((LinearMap.snd k X Y).comp L.subtype).comp (i.comp r), ?_⟩
  intro x hx
  rw [← projection_range] at hx
  have h₁ : r x = (⟨x,hx⟩ : P) := DFunLike.congr_fun hr (⟨x,hx⟩ : P)
  have h₂ : (i (r x)).val.1 = x := by
    rw [h₁]
    exact congrArg Subtype.val (DFunLike.congr_fun hi (⟨x,hx⟩ : P))
  change (x,(i (r x)).val.2) ∈ L
  have hp := (i (r x)).property
  exact (show (i (r x)).val = (x,(i (r x)).val.2) from Prod.ext h₂ rfl) ▸ hp

theorem layers {f : X →ₗ[k] Y} (hf : Lift L f) (x : X) (y : Y) :
    (x,y) ∈ L ↔ x ∈ base L ∧ y - f x ∈ vertical L := by
  constructor
  · intro h
    have hx := (mem_base L x).mpr ⟨y,h⟩
    exact ⟨hx,(mem_vertical L _).mpr (by simpa using L.sub_mem h (hf x hx))⟩
  · rintro ⟨hx,hy⟩
    simpa using L.add_mem ((mem_vertical L _).mp hy) (hf x hx)

theorem match_base {f g : X →ₗ[k] Y} (hf : Lift L f) (hg : Lift M g) :
    base (L ⊓ M) = (base L ⊓ base M) ⊓ (vertical L ⊔ vertical M).comap (f-g) := by
  ext x
  rw [mem_base]
  constructor
  · rintro ⟨y,h,h'⟩
    obtain ⟨a,b⟩ := (layers L hf x y).mp h
    obtain ⟨c,d⟩ := (layers M hg x y).mp h'
    refine ⟨⟨a,c⟩,Submodule.mem_sup.mpr ⟨_,(vertical L).neg_mem b,_,d,?_⟩⟩
    rw [LinearMap.sub_apply]
    abel
  · rintro ⟨⟨a,b⟩,c⟩
    obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp c
    rw [LinearMap.sub_apply] at e
    refine ⟨f x-u, (layers L hf _ _).mpr ⟨a,?_⟩, (layers M hg _ _).mpr ⟨b,?_⟩⟩
    · rw [sub_right_comm,sub_self,zero_sub]
      exact (vertical L).neg_mem hu
    · rw [sub_right_comm,← e,add_sub_cancel_left]
      exact hv

theorem intersection [FiniteDimensional k X] [FiniteDimensional k Y]
    {f g : X →ₗ[k] Y} (hf : Lift L f) (hg : Lift M g) :
    finrank k ↥(L ⊓ M) =
      finrank k ↥((base L ⊓ base M) ⊓ (vertical L ⊔ vertical M).comap (f-g)) +
      finrank k ↥(vertical L ⊓ vertical M) := by
  rw [← match_base L M hf hg]
  exact (dimension (L ⊓ M)).symm

variable {V : Type} [AddCommGroup V] [Module k V]
/-- Coordinate order is ((c,a),b) for the classes 2, -1, 5 respectively. -/
abbrev Triple (V : Type) := (V × V) × V
variable (D : Submodule k (Triple V)) (B : LinearMap.BilinForm k V)
def K5 := vertical D
def C := base (base D)
def A := vertical (base D)
def form (x y : Triple V) := B x.1.2 y.1.2 + B x.2 y.1.1 + B x.1.1 y.2

theorem decomposition {f : V →ₗ[k] V} {g : (V × V) →ₗ[k] V}
    (hf : Lift (base D) f) (hg : Lift D g) (a b c : V) :
    ((c,a),b) ∈ D ↔ (c ∈ C D ∧ a - f c ∈ A D) ∧ b - g (c,a) ∈ K5 D := by
  rw [layers D hg, layers (base D) hf]
  rfl

variable [FiniteDimensional k V]
theorem lagrangian {n : ℕ} (hn : finrank k V = 2*n) (hD : finrank k D = 3*n)
    (hb : B.Nondegenerate)
    (iso : ∀ x ∈ D, ∀ y ∈ D, form B x y = 0) :
    C D = B.orthogonal (K5 D) ∧ A D = B.orthogonal (A D) ∧
      finrank k (A D) = n ∧ finrank k (C D) + finrank k (K5 D) = 2*n := by
  have hc : C D ≤ B.orthogonal (K5 D) := by
    intro c h
    obtain ⟨a,h⟩ := (mem_base (base D) c).mp h
    obtain ⟨b,h⟩ := (mem_base D (c,a)).mp h
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro b' h'
    simpa [form] using iso (0,b') h' ((c,a),b) h
  have hi : A D ≤ B.orthogonal (A D) := by
    intro a h
    obtain ⟨b,h⟩ := (mem_base D (0,a)).mp h
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro a' h'
    obtain ⟨b',h'⟩ := (mem_base D (0,a')).mp h'
    simpa [form] using iso ((0,a'),b') h' ((0,a),b) h
  have hc' := Submodule.finrank_mono hc
  have hi' := Submodule.finrank_mono hi
  have hk := (K5 D).finrank_le
  have h₁ : finrank k (base D) + finrank k (K5 D) = 3*n := (dimension D).trans hD
  have h₂ : finrank k (C D) + finrank k (A D) = finrank k (base D) := dimension (base D)
  rw [LinearMap.BilinForm.finrank_orthogonal hb, hn] at hc' hi'
  refine ⟨Submodule.eq_of_le_of_finrank_eq hc ?_, Submodule.eq_of_le_of_finrank_eq hi ?_, ?_, ?_⟩
  all_goals try rw [LinearMap.BilinForm.finrank_orthogonal hb, hn]
  all_goals omega

end
end SelmerDescent.Dyadic
