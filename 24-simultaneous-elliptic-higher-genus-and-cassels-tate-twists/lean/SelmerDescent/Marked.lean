import SelmerDescent.Flags
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Marked
open Module LinearMap Intervals Flags
noncomputable section

local notation "Sub" => Submodule F
local notation "Form" => LinearMap.BilinForm F
variable {V : Type} [AddCommGroup V] [Module F V]

lemma orth_join (B : Form V) (U W : Sub V) :
    B.orthogonal (U ⊔ W) = B.orthogonal U ⊓ B.orthogonal W := by
  ext z
  simp only [Submodule.mem_inf,BilinForm.mem_orthogonal_iff]
  constructor
  · intro h
    exact ⟨fun x hx => h x ((show U ≤ U ⊔ W from le_sup_left) hx),
      fun x hx => h x ((show W ≤ U ⊔ W from le_sup_right) hx)⟩
  rintro ⟨a,b⟩ x hx
  obtain ⟨y,hy,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
  simp [a _ hy,b _ hw]

def Distributes (A K C : Sub V) : Prop := A ⊓ (K ⊔ C) = A ⊓ K ⊔ A ⊓ C

/-- Algebraic step for the two colours of even cuts in a dyadic tree. -/
theorem cuts (B : Form V) (alt : Alt B) (A K C E₀ E₁ : Sub V)
    (ac : A ≤ B.orthogonal A) (kc : C ≤ B.orthogonal K)
    (zero : E₀ ≤ K) (one : E₁ ≤ A ⊓ C)
    (full : B.orthogonal (E₀ ⊔ E₁) ≤ E₀ ⊔ E₁) :
    Distributes A K C := by
  refine le_antisymm ?_ (sup_le (inf_le_inf_left A le_sup_left) (inf_le_inf_left A le_sup_right))
  rintro _ ⟨ha,h⟩
  obtain ⟨k,hk,c,hc,rfl⟩ := Submodule.mem_sup.mp h
  have he : c ∈ B.orthogonal (E₀ ⊔ E₁) := by
    rw [orth_join]
    refine ⟨BilinForm.orthogonal_le zero (kc hc), BilinForm.mem_orthogonal_iff.mpr ?_⟩
    intro e h₁
    have h₂ := BilinForm.mem_orthogonal_iff.mp (ac ha) e (one h₁).1
    have h₃ := BilinForm.mem_orthogonal_iff.mp (kc (one h₁).2) k hk
    rwa [map_add,Cocycle.symmetry B alt e k,h₃,zero_add] at h₂
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (full he)
  rw [← add_assoc] at ha ⊢
  exact Submodule.mem_sup.mpr ⟨_,⟨by simpa using A.sub_mem ha (one hv).1,
    K.add_mem hk (zero hu)⟩,_,one hv,rfl⟩

/-- A symplectic space with an arbitrary subspace and a Lagrangian. -/
structure Space where
  carrier : Type
  [group : AddCommGroup carrier]
  [module : Module F carrier]
  [finite : FiniteDimensional F carrier]
  B : Form carrier
  K : Sub carrier
  A : Sub carrier
  alt : Alt B
  nd : B.Nondegenerate
  lag : B.orthogonal A = A

attribute [instance] Space.group Space.module Space.finite

variable (X Y Z : Space)
def C := X.B.orthogonal X.K
def R := X.K ⊓ C X
def n := finrank F X.A
def k := finrank F X.K
def d := finrank F (R X)
def j := finrank F ↥(X.A ⊓ X.K)
def h := finrank F ↥(X.A ⊓ R X)
def j' := finrank F ↥(X.A ⊓ C X)
def stats := (n X,k X,d X,j X,h X)

lemma reflB : X.B.IsRefl := (show X.B.IsAlt from X.alt).isRefl

lemma dim : finrank F X.carrier = 2 * n X := by
  have a := BilinForm.finrank_orthogonal X.nd X.A
  rw [X.lag] at a
  have := X.A.finrank_le
  unfold n
  omega

lemma orth_C : X.B.orthogonal (C X) = X.K := BilinForm.orthogonal_orthogonal X.nd (reflB X) _

lemma reduce (W : Sub X.carrier) :
    finrank F ↥(X.A ⊓ X.B.orthogonal W) + finrank F W =
      n X + finrank F ↥(X.A ⊓ W) := by
  have a := BilinForm.finrank_orthogonal X.nd (X.A ⊔ W)
  rw [orth_join,X.lag,dim] at a
  have b := Submodule.finrank_sup_add_finrank_inf_eq X.A W
  have c := (X.A ⊔ W).finrank_le
  rw [dim] at c
  unfold n at *
  omega

lemma balance : j' X + k X = n X + j X := reduce X X.K

lemma gap : finrank F ↥(X.A ⊓ (X.K ⊔ C X)) + d X = n X + h X := by
  have a := reduce X (R X)
  have b : R X = X.B.orthogonal (X.K ⊔ C X) := by
    rw [orth_join,orth_C,inf_comm]; rfl
  rw [b,BilinForm.orthogonal_orthogonal X.nd (reflB X),← b] at a
  exact a

lemma pieces : finrank F ↥(X.A ⊓ X.K ⊔ X.A ⊓ C X) + h X = j X + j' X := by
  have a := Submodule.finrank_sup_add_finrank_inf_eq (X.A ⊓ X.K) (X.A ⊓ C X)
  rw [show (X.A ⊓ X.K) ⊓ (X.A ⊓ C X) = X.A ⊓ R X by unfold R; ac_rfl] at a
  exact a

def label (n₀ d₀ b c h₀ t : ℕ) : Prop :=
  n X = n₀ ∧ d X = d₀ ∧ k X = d₀ + 2*b ∧ h X = h₀ ∧
    j X + t = h₀ + b ∧ j' X + t = h₀ + c

def Legal (n₀ d₀ b c h₀ t : ℕ) : Prop :=
  d₀ + b + c = n₀ ∧ h₀ ≤ d₀ ∧ t ≤ b ∧ t ≤ c

lemma exists_label :
    ∃ b c t, Legal (n X) (d X) b c (h X) t ∧ label X (n X) (d X) b c (h X) t := by
  obtain ⟨b,hb⟩ := alternating_rank X.alt X.K
  change k X = d X + 2*b at hb
  have s₁ : h X ≤ d X := Submodule.finrank_mono inf_le_right
  have s₂ : h X ≤ j X := Submodule.finrank_mono (inf_le_inf_left _ inf_le_left)
  have s₃ : h X ≤ j' X := Submodule.finrank_mono (inf_le_inf_left _ inf_le_right)
  have l := Submodule.finrank_mono (show X.A ⊓ X.K ⊔ X.A ⊓ C X ≤ X.A ⊓ (X.K ⊔ C X) from
    sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
  have g := gap X
  have a := pieces X
  have e := balance X
  refine ⟨b,n X - d X - b, h X + b - j X, ?_⟩
  unfold Legal label
  omega

theorem split_iff {N D b c H t : ℕ} (law : Legal N D b c H t)
    (hx : label X N D b c H t) :
    Distributes X.A X.K (C X) ↔ t = 0 := by
  have g := gap X
  have a := pieces X
  unfold Legal at law
  unfold label at hx
  constructor
  · intro e
    rw [show X.A ⊓ (X.K ⊔ C X) = _ from e] at g
    omega
  intro e
  exact (Submodule.eq_of_le_of_finrank_eq
    (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)) (by omega)).symm

/-- The equivalence relation uses actual symplectic coordinate changes. -/
def Iso : Prop :=
  ∃ e : X.carrier ≃ₗ[F] Y.carrier, (∀ u v, Y.B (e u) (e v) = X.B u v) ∧
    (∀ u, e u ∈ Y.K ↔ u ∈ X.K) ∧ (∀ u, e u ∈ Y.A ↔ u ∈ X.A)

lemma iso_refl : Iso X X := ⟨LinearEquiv.refl F _,fun _ _ => rfl,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
lemma iso_symm (e : Iso X Y) : Iso Y X := by
  obtain ⟨f,hf,a,b⟩ := e
  refine ⟨f.symm,fun u v => ?_,fun u => ?_,fun u => ?_⟩
  · simpa using (hf (f.symm u) (f.symm v)).symm
  · simpa using (a (f.symm u)).symm
  · simpa using (b (f.symm u)).symm

lemma iso_trans (e : Iso X Y) (e' : Iso Y Z) : Iso X Z := by
  obtain ⟨f,hf,a,b⟩ := e
  obtain ⟨g,hg,c,i⟩ := e'
  exact ⟨f.trans g,fun u v => (hg (f u) (f v)).trans (hf u v),
    fun u => (c (f u)).trans (a u),fun u => (i (f u)).trans (b u)⟩

theorem invariant (e : Iso X Y) : stats X = stats Y := by
  obtain ⟨f,hf,a,b⟩ := e
  have c (u : X.carrier) : f u ∈ C Y ↔ u ∈ C X := by
    simp only [C,BilinForm.mem_orthogonal_iff]
    exact ⟨fun q x hx => (hf x u).symm.trans (q _ ((a x).mpr hx)), by
      intro q y
      obtain ⟨x,rfl⟩ := f.surjective y
      exact fun hy => (hf x u).trans (q x ((a x).mp hy))⟩
  have eq (U : Sub X.carrier) (W : Sub Y.carrier) (m : ∀ u, f u ∈ W ↔ u ∈ U) :
      finrank F U = finrank F W := by
    have t : U.map f.toLinearMap = W := by
      ext y
      obtain ⟨u,rfl⟩ := f.surjective y
      simp only [Submodule.mem_map,LinearEquiv.coe_coe,f.injective.eq_iff,exists_eq_right,m]
    rw [← t]
    exact (U.equivMapOfInjective _ f.injective).finrank_eq
  unfold stats n k d j h R
  exact congrArg₂ Prod.mk (eq _ _ b) (congrArg₂ Prod.mk (eq _ _ a)
    (congrArg₂ Prod.mk (eq _ _ fun u => and_congr (a u) (c u))
    (congrArg₂ Prod.mk (eq _ _ fun u => and_congr (b u) (a u))
      (eq _ _ fun u => and_congr (b u) (and_congr (a u) (c u))))))

def plus : Space where
  carrier := X.carrier × Y.carrier
  B := orthSum X.B Y.B
  K := X.K.prod Y.K
  A := X.A.prod Y.A
  alt z := by rw [Flags.sum_apply,X.alt _,Y.alt _,zero_add]
  nd := sum_nd X.nd Y.nd
  lag := by rw [sum_orth,X.lag,Y.lag]

lemma add_iso (e : Iso Y Z) : Iso (plus X Y) (plus X Z) := by
  obtain ⟨f,hf,a,b⟩ := e
  refine ⟨(LinearEquiv.refl F X.carrier).prodCongr f,fun u v => ?_,
    fun u => and_congr Iff.rfl (a u.2),fun u => and_congr Iff.rfl (b u.2)⟩
  exact congrArg (X.B u.1 v.1 + ·) (hf u.2 v.2)

lemma plus_stats : stats (plus X Y) = (n X+n Y,k X+k Y,d X+d Y,j X+j Y,h X+h Y) := by
  unfold stats n k d j h R C plus
  rw [sum_orth,Submodule.prod_inf_prod,Submodule.prod_inf_prod,Submodule.prod_inf_prod,prod_dim,prod_dim,prod_dim,prod_dim,prod_dim]

end
end SelmerDescent.Marked
