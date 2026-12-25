import SelmerDescent.Intervals
import SelmerDescent.Dyadic
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Flags
open Module LinearMap
-- Prefer the direct flatness instance of a field over itself.
attribute [local instance 2000] Module.Flat.self
noncomputable section

open Intervals
def Allowed (n k r j : ℕ) : Prop :=
  r % 2 = 0 ∧ r ≤ k ∧ 2*k ≤ 2*n+r ∧ 2*j+r ≤ 2*k ∧ k ≤ n+j

variable {V U : Type} [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
local notation "Sub" => Submodule F
local notation "Form" => LinearMap.BilinForm F


variable [FiniteDimensional F V]

theorem bounds (B : Form V) (h : Alt B) (hn : B.Nondegenerate) (K A : Sub V)
    {n : ℕ} (dim : finrank F V = 2*n) (da : finrank F A = n) (ha : A ≤ B.orthogonal A) :
    Allowed n (finrank F K) (finrank F K - finrank F (rad B K)) (finrank F ↥(K ⊓ A)) := by
  let I := K ⊓ A
  have hi : B.orthogonal K ⊔ I ≤ B.orthogonal I :=
    sup_le (BilinForm.orthogonal_le inf_le_left)
      (le_trans inf_le_right (ha.trans (BilinForm.orthogonal_le inf_le_right)))
  have he : B.orthogonal K ⊓ I ≤ rad B K :=
    le_inf (le_trans inf_le_right inf_le_left) inf_le_left
  have e := Submodule.finrank_mono hi
  have f := Submodule.finrank_mono he
  have g := Submodule.finrank_sup_add_finrank_inf_eq (B.orthogonal K) I
  have a := Submodule.finrank_sup_add_finrank_inf_eq K A
  have b := (K ⊔ A).finrank_le
  have c := Submodule.finrank_mono (show rad B K ≤ B.orthogonal K from inf_le_right)
  have d := K.finrank_le
  obtain ⟨j,hj⟩ := alternating_rank h K
  rw [BilinForm.finrank_orthogonal hn,dim] at e c
  rw [BilinForm.finrank_orthogonal hn] at g
  unfold I at e f g
  unfold Allowed
  omega

theorem dyadic_types (B : Form V) (h : Alt B) (hn : B.Nondegenerate)
    (D : Sub (Dyadic.Triple V)) {n : ℕ} (dim : finrank F V = 2*n)
    (dd : finrank F D = 3*n) (iso : ∀ x ∈ D, ∀ y ∈ D, Dyadic.form B x y = 0) :
    Allowed n (finrank F (Dyadic.K5 D))
      (finrank F (Dyadic.K5 D) - finrank F (rad B (Dyadic.K5 D)))
      (finrank F ↥(Dyadic.K5 D ⊓ Dyadic.A D)) := by
  obtain ⟨_,e,a,_⟩ := Dyadic.lagrangian D B dim dd hn iso
  exact bounds B h hn _ _ dim a e.le

def Realizes (n k r j : ℕ) : Prop :=
  ∃ (X : Type) (_ : AddCommGroup X) (_ : Module F X) (_ : FiniteDimensional F X)
    (B : Form X) (K A : Sub X), Alt B ∧ B.Nondegenerate ∧ finrank F X = 2*n ∧
      finrank F A = n ∧ A ≤ B.orthogonal A ∧ finrank F K = k ∧
      finrank F (rad B K) + r = k ∧ finrank F ↥(K ⊓ A) = j

end
noncomputable section
local notation "Sub" => Submodule F
local notation "Form" => LinearMap.BilinForm F
variable {V U : Type} [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]

open Intervals
def orthSum (B : Form V) (C : Form U) : Form (V × U) :=
  B.compl₁₂ (fst F V U) (fst F V U) + C.compl₁₂ (snd F V U) (snd F V U)

lemma sum_apply (B : Form V) (C : Form U) (x y : V × U) :
    orthSum B C x y = B x.1 y.1 + C x.2 y.2 := rfl

lemma sum_nd {B : Form V} {C : Form U} (b : B.Nondegenerate) (c : C.Nondegenerate) :
    (orthSum B C).Nondegenerate := by
  constructor
  · intro x h
    exact Prod.ext (b.1 _ fun z => by simpa [sum_apply] using h (z,0))
      (c.1 _ fun z => by simpa [sum_apply] using h (0,z))
  · intro x h
    exact Prod.ext (b.2 _ fun z => by simpa [sum_apply] using h (z,0))
      (c.2 _ fun z => by simpa [sum_apply] using h (0,z))

lemma sum_orth (B : Form V) (C : Form U) (K : Sub V) (L : Sub U) :
    (orthSum B C).orthogonal (K.prod L) = (B.orthogonal K).prod (C.orthogonal L) := by
  ext x
  simp only [Submodule.mem_prod,BilinForm.mem_orthogonal_iff,sum_apply]
  exact ⟨fun h => ⟨fun z hz => by simpa using h (z,0) ⟨hz,L.zero_mem⟩,
    fun z hz => by simpa using h (0,z) ⟨K.zero_mem,hz⟩⟩,fun h z hz => by
    rw [h.1 _ hz.1,h.2 _ hz.2,zero_add]⟩

lemma prod_dim [FiniteDimensional F V] [FiniteDimensional F U] (K : Sub V) (L : Sub U) :
    finrank F (K.prod L) = finrank F K + finrank F L := by
  rw [(K.prodEquiv L).finrank_eq,finrank_prod]

theorem combine {n k r j n' k' r' j' : ℕ} (x : Realizes n k r j) (y : Realizes n' k' r' j') :
    Realizes (n+n') (k+k') (r+r') (j+j') := by
  obtain ⟨X,_,_,_,B,K,A,b,nb,dx,da,ha,dk,dr,dj⟩ := x
  obtain ⟨Y,_,_,_,C,L,P,c,nc,dy,dp,hp,dl,ds,di⟩ := y
  refine ⟨X × Y,inferInstance,inferInstance,inferInstance,orthSum B C,K.prod L,A.prod P,
    fun z => by rw [sum_apply,b _,c _,zero_add],sum_nd nb nc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [finrank_prod,dx,dy,Nat.mul_add]
  · rw [prod_dim,da,dp]
  · rw [sum_orth]
    exact fun _ z => ⟨ha z.1,hp z.2⟩
  · rw [prod_dim,dk,dl]
  · rw [rad,sum_orth,Submodule.prod_inf_prod,prod_dim]
    unfold rad at dr ds
    omega
  · rw [Submodule.prod_inf_prod,prod_dim,dj,di]

end

noncomputable section
open Intervals
local notation "P" => F × F
local notation "Sub" => Submodule F

def plane := wedge (fst F F F) (snd F F F)
def axis : Sub P := (⊤ : Sub F).prod (⊥ : Sub F)

lemma alt_plane : Alt plane := by
  intro x
  simp [plane, wedge, mul_comm, twice]

lemma nd_plane : plane.Nondegenerate := by
  have h (x : P) (hx : ∀ y, plane x y = 0) : x = 0 :=
    Prod.ext (by simpa [plane,wedge] using hx (0,1)) (by simpa [plane,wedge] using hx (1,0))
  exact ⟨h,fun x hx => h x fun y => (Cocycle.symmetry plane alt_plane x y).trans (hx y)⟩

lemma dim_plane : finrank F P = 2 := by simp [finrank_prod]
lemma dim_axis : finrank F axis = 1 := by rw [axis,prod_dim,finrank_top,finrank_bot,finrank_self]
lemma iso_axis : axis ≤ plane.orthogonal axis := by
  intro x hx
  exact BilinForm.mem_orthogonal_iff.mpr fun y hy => by
    simp [plane,wedge,show x.2 = 0 from hx.2,show y.2 = 0 from hy.2]

lemma zero_case : Realizes 0 0 0 0 := by
  refine ⟨Vec 0,inferInstance,inferInstance,inferInstance,0,⊥,⊥,fun _ => rfl,
    ⟨fun _ _ => Subsingleton.elim _ _,fun _ _ => Subsingleton.elim _ _⟩,
    ?_,?_,bot_le,?_,?_,?_⟩ <;> simp [Vec]
  rw [rad,bot_inf_eq]

lemma empty_case : Realizes 1 0 0 0 := by
  refine ⟨P,inferInstance,inferInstance,inferInstance,plane,⊥,axis,alt_plane,nd_plane,
    dim_plane,dim_axis,iso_axis,?_,?_,?_⟩ <;> simp
  rw [rad,bot_inf_eq]

lemma common_case : Realizes 1 1 0 1 := by
  refine ⟨P,inferInstance,inferInstance,inferInstance,plane,axis,axis,alt_plane,nd_plane,
    dim_plane,dim_axis,iso_axis,dim_axis,?_,?_⟩
  · rw [rad,inf_eq_left.mpr iso_axis,dim_axis]
  rw [inf_idem,dim_axis]

lemma opposite_case : Realizes 1 1 0 0 := by
  let K := (⊥ : Sub F).prod (⊤ : Sub F)
  have iso : K ≤ plane.orthogonal K := by
    intro x hx
    exact BilinForm.mem_orthogonal_iff.mpr fun y hy => by
      simp [plane,wedge,show x.1 = 0 from hx.1,show y.1 = 0 from hy.1]
  have h : finrank F K = 1 := by simp [K,prod_dim]
  refine ⟨P,inferInstance,inferInstance,inferInstance,plane,K,axis,alt_plane,nd_plane,
    dim_plane,dim_axis,iso_axis,h,?_,?_⟩
  · rw [rad,inf_eq_left.mpr iso,h]
  unfold K
  rw [axis,Submodule.prod_inf_prod,prod_dim]
  simp

lemma full_case : Realizes 1 2 2 1 := by
  refine ⟨P,inferInstance,inferInstance,inferInstance,plane,⊤,axis,alt_plane,nd_plane,
    dim_plane,dim_axis,iso_axis,?_,?_,?_⟩
  · rw [finrank_top,dim_plane]
  · rw [rad,top_inf_eq,BilinForm.finrank_orthogonal nd_plane,finrank_top,Nat.sub_self]
  rw [top_inf_eq,dim_axis]

lemma graph_case : Realizes 2 2 2 0 := by
  let M := LinearMap.id (R := F) (M := P)
  let A := (M.prod M).range
  let K := (⊤ : Sub P).prod (⊥ : Sub P)
  have da : finrank F A = 2 := by
    have inj : Function.Injective (M.prod M) := fun _ _ h => congrArg Prod.fst h
    exact (finrank_range_of_inj inj).trans dim_plane
  have ha : A ≤ (orthSum plane plane).orthogonal A := by
    rintro _ ⟨x,rfl⟩
    apply BilinForm.mem_orthogonal_iff.mpr
    rintro _ ⟨y,rfl⟩
    exact twice (plane y x)
  have e : K ⊓ A = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨h,x,rfl⟩
    have z : x = 0 := h.2
    rw [z,map_zero]
    exact Submodule.zero_mem _
  refine ⟨P × P,inferInstance,inferInstance,inferInstance,orthSum plane plane,K,A,
    fun z => by rw [sum_apply,alt_plane _,alt_plane _,zero_add],sum_nd nd_plane nd_plane,
    ?_,da,ha,?_,?_,?_⟩
  · rw [finrank_prod,dim_plane]
  · unfold K
    rw [prod_dim,finrank_top,finrank_bot,dim_plane]
  · unfold K
    rw [rad,sum_orth,Submodule.prod_inf_prod,prod_dim,top_inf_eq,bot_inf_eq,
      BilinForm.finrank_orthogonal nd_plane,finrank_top,finrank_bot,Nat.sub_self]
  rw [e,finrank_bot]

theorem exact_types (n k r j : ℕ) : Realizes n k r j ↔ Allowed n k r j := by
  constructor
  · rintro ⟨X,_,_,_,B,K,A,h,hn,dx,da,ha,dk,dr,dj⟩
    have v := bounds B h hn K A dx da ha
    rwa [dk,dj,show k - finrank F (rad B K) = r by omega] at v
  intro h
  unfold Allowed at h
  by_cases hn : n = 0
  · obtain ⟨rfl,rfl,rfl,rfl⟩ : n = 0 ∧ k = 0 ∧ r = 0 ∧ j = 0 := by omega
    exact zero_case
  by_cases hk : k = 0
  · obtain ⟨rfl,rfl,rfl⟩ : k = 0 ∧ r = 0 ∧ j = 0 := by omega
    have e := combine ((exact_types (n-1) 0 0 0).mpr (by unfold Allowed; omega)) empty_case
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at e
  by_cases hd : r < k
  · by_cases hj : 2*j+r < 2*k
    · have e := combine ((exact_types (n-1) (k-1) r j).mpr (by unfold Allowed; omega)) opposite_case
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ n),Nat.sub_add_cancel (by omega : 1 ≤ k)] at e
    have e := combine ((exact_types (n-1) (k-1) r (j-1)).mpr (by unfold Allowed; omega)) common_case
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n),Nat.sub_add_cancel (by omega : 1 ≤ k),
      Nat.sub_add_cancel (by omega : 1 ≤ j)] at e
  by_cases hj : j = 0
  · subst j
    have e := combine ((exact_types (n-2) (k-2) (r-2) 0).mpr (by unfold Allowed; omega)) graph_case
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ n),Nat.sub_add_cancel (by omega : 2 ≤ k),
      Nat.sub_add_cancel (by omega : 2 ≤ r)] at e
  have e := combine ((exact_types (n-1) (k-2) (r-2) (j-1)).mpr (by unfold Allowed; omega)) full_case
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n),Nat.sub_add_cancel (by omega : 2 ≤ k),
    Nat.sub_add_cancel (by omega : 2 ≤ r),Nat.sub_add_cancel (by omega : 1 ≤ j)] at e
termination_by n
decreasing_by all_goals omega

end

noncomputable section
open Intervals
local notation "Sub" => Submodule F

theorem lift {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {n : ℕ} (B : LinearMap.BilinForm F V) (h : Alt B) (hn : B.Nondegenerate)
    (K A : Sub V) (dim : finrank F V = 2*n) (da : finrank F A = n)
    (ha : A ≤ B.orthogonal A) :
    ∃ D : Sub (Dyadic.Triple V), finrank F D = 3*n ∧
      (∀ x ∈ D, ∀ y ∈ D, Dyadic.form B x y = 0) ∧ Dyadic.K5 D = K ∧ Dyadic.A D = A := by
  let D := ((B.orthogonal K).prod A).prod K
  refine ⟨D,?_,?_,?_,?_⟩
  · unfold D
    rw [prod_dim,prod_dim,BilinForm.finrank_orthogonal hn]
    have := K.finrank_le
    omega
  · intro x hx y hy
    unfold Dyadic.form
    rw [BilinForm.mem_orthogonal_iff.mp (ha hy.1.2) _ hx.1.2,
      BilinForm.mem_orthogonal_iff.mp hy.1.1 _ hx.2,Cocycle.symmetry B h x.1.1 y.2,
      BilinForm.mem_orthogonal_iff.mp hx.1.1 _ hy.2,zero_add,zero_add]
  · ext z
    exact ⟨fun hz => hz.2, fun hz => ⟨Submodule.zero_mem _,hz⟩⟩
  · ext z
    rw [Dyadic.A,Dyadic.mem_vertical,Dyadic.mem_base]
    exact ⟨fun ⟨_,hz⟩ => hz.1.2,fun hz => ⟨0,⟨Submodule.zero_mem _,hz⟩,K.zero_mem⟩⟩

end

instance allowedDec (n k r j : ℕ) : Decidable (Allowed n k r j) := by
  unfold Allowed
  infer_instance

def triples (n : ℕ) :=
  ((Finset.range (2*n+1)) ×ˢ (Finset.range (2*n+1)) ×ˢ (Finset.range (n+1))).filter
    fun w => Allowed n w.1 w.2.1 w.2.2

theorem mem_triples (n k r j : ℕ) : (k,r,j) ∈ triples n ↔ Realizes n k r j := by
  simp only [triples,Finset.mem_filter,Finset.mem_product,Finset.mem_range,exact_types]
  unfold Allowed
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem two_and_three : (triples 2).card = 11 ∧ (triples 3).card = 23 := by decide

end SelmerDescent.Flags
