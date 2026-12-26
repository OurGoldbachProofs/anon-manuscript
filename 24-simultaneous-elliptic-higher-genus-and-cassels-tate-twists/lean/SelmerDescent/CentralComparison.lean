import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.CentralComparison
abbrev F := ZMod 2

variable {G : Type} [Group G]

/-- Three independent coefficients are allowed for the central error.
The kernel of the map to the group can be nontrivial. -/
def residual (e : F → F → F → G) (g h : G) :=
  ∃ t : G, ∃ i j k : F, t * h * t⁻¹ = g * e i j k

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
def detects (a : F → F → A) : Prop :=
  ∀ i j, a i j = 0 → i = 0 ∧ j = 0

/-- A list contains every tested lift and no nontrivial translated error. -/
def isolated (X : Set A) (b : A) (a : F → F → A) : Prop :=
  ∀ i j, b + a i j ∈ X → b + a i j = b

lemma isolate (X : Set A) (b : A) (a : F → F → A) (ha : detects a)
    (hs : isolated X b a) (i j : F) (hi : b + a i j ∈ X) : i = 0 ∧ j = 0 := by
  apply ha
  exact add_left_cancel ((hs i j hi).trans (add_zero b).symm)

/-- In bases adapted to distinct hyperplanes their exterior squares
are the two omitted coordinate lines. -/
theorem joint (e : F → F → F → G) (he : e 0 0 0 = 1) (g h : G)
    (hr : residual e g h)
    (X : Set A) (Y : Set B) (x : A) (y : B) (a : F → F → A) (b : F → F → B)
    (ha : detects a) (hb : detects b)
    (sa : isolated X x a) (sb : isolated Y y b)
    (covers : ∀ t : G, ∀ i j k : F, t*h*t⁻¹ = g*e i j k →
      x + a i j ∈ X ∧ y + b i k ∈ Y) : IsConj h g := by
  obtain ⟨t,i,j,k,ht⟩ := hr
  obtain ⟨u,v⟩ := covers t i j k ht
  obtain ⟨rfl,rfl⟩ := isolate X x a ha sa i j u
  have hk := (isolate Y y b hb sb 0 k v).2
  rw [hk,he,mul_one] at ht
  exact ⟨⟨t,t⁻¹,mul_inv_cancel t,inv_mul_cancel t⟩,mul_inv_eq_iff_eq_mul.mp ht⟩

/-- Products of commutators with a fixed letter reduce to one
commutator when the moving entries commute with the differences. -/
def comm (g x : G) := g*x*g⁻¹*x⁻¹

lemma product_step (g x y : G) (hc : Commute x (comm g y)) :
    comm g (x*y) = comm g x * comm g y := by
  calc
    comm g (x*y) = comm g x * (x * comm g y * x⁻¹) := by
      unfold comm
      group
    _ = _ := by rw [hc.eq,mul_inv_cancel_right]

lemma collect (g : G) (K : Subgroup G)
    (stable : ∀ y ∈ K, comm g y ∈ K)
    (abel : ∀ x ∈ K, ∀ y ∈ K, Commute x y)
    (L : List G) (entries : ∀ x ∈ L, x ∈ K) :
    L.prod ∈ K ∧ (L.map (comm g)).prod = comm g L.prod := by
  induction L with
  | nil => simp [comm]
  | cons a t ih =>
    have h := entries a (List.mem_cons_self ..)
    obtain ⟨p,q⟩ := ih fun x hx => entries x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons,List.map_cons,List.prod_cons,q,product_step g a t.prod
      (abel _ h _ (stable _ p))]
    exact ⟨K.mul_mem h p,rfl⟩

end SelmerDescent.CentralComparison
