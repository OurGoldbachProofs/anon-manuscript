import AlgebraicLifting.Resultants.HomogeneousSlices

/-! Descending one socle degree by exchanging a coordinate and an equation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open MvPolynomial

section Ring

variable {A : Type*} [CommRing A] {I : Ideal A} {x f : A}

def adjoinOne (I : Ideal A) (x : A) := I ⊔ Ideal.span {x}
def cancellable (I : Ideal A) (x : A) := ∀ p, x*p ∈ I → p ∈ I

theorem old_mem {p : A} (h : p ∈ I) : p ∈ adjoinOne I x :=
  (le_sup_left : I ≤ I ⊔ Ideal.span {x}) h

theorem new_mem (I : Ideal A) (x : A) : x ∈ adjoinOne I x :=
  (le_sup_right : Ideal.span {x} ≤ I ⊔ Ideal.span {x}) (Ideal.subset_span (by simp))

theorem mem_adjoinOne {p : A} :
    p ∈ adjoinOne I x ↔ ∃ a, p - x*a ∈ I := by
  constructor
  · intro h
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp h
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hv
    exact ⟨a,by rw [← he,add_sub_cancel_right]; exact hu⟩
  · rintro ⟨a,ha⟩
    exact Submodule.mem_sup.mpr ⟨_,ha,_,Ideal.mem_span_singleton.mpr (dvd_mul_right x a),
      sub_add_cancel _ _⟩

theorem adjoin_swap (I : Ideal A) (x y : A) :
    adjoinOne (adjoinOne I x) y = adjoinOne (adjoinOne I y) x := by
  unfold adjoinOne
  ac_rfl

theorem cancel_exchange {p q : A} (hx : cancellable I x) (he : x*p - f*q ∈ I)
    (hq : q ∈ adjoinOne I x) : p ∈ adjoinOne I f := by
  obtain ⟨t,ht⟩ := mem_adjoinOne.mp hq
  apply mem_adjoinOne.mpr
  refine ⟨t,hx _ ?_⟩
  rw [show x*(p-f*t) = (x*p-f*q) + f*(q-x*t) by ring]
  exact I.add_mem he (I.mul_mem_left _ ht)

theorem cancel_swap (hx : cancellable I x) (hf : cancellable (adjoinOne I x) f) :
    cancellable (adjoinOne I f) x := by
  intro p hp
  obtain ⟨q,hq⟩ := mem_adjoinOne.mp hp
  apply cancel_exchange hx hq
  apply hf
  exact mem_adjoinOne.mpr ⟨p,by rw [← neg_sub]; exact I.neg_mem hq⟩

theorem cancellable_pow (hx : cancellable I x) (n : ℕ) : cancellable I (x^n) := by
  induction n with
  | zero => intro p hp; simpa using hp
  | succ n ih =>
    intro p hp
    rw [pow_succ',mul_assoc] at hp
    exact ih _ (hx _ hp)

end Ring

variable {R : Type*} [CommRing R] {I : Ideal (Form R)} {f : Form R}

def gradedIdeal (I : Ideal (Form R)) : Prop := ∀ p ∈ I, ∀ n, clip n 0 p ∈ I

theorem graded_bot : gradedIdeal (⊥ : Ideal (Form R)) := by
  intro p hp n
  rw [Ideal.mem_bot] at hp
  simp [hp,clip]

theorem graded_adjoinOne {a : ℕ} (hI : gradedIdeal I) (hf : f.IsHomogeneous a) :
    gradedIdeal (adjoinOne I f) := by
  intro p hp n
  obtain ⟨q,hq⟩ := mem_adjoinOne.mp hp
  apply mem_adjoinOne.mpr
  refine ⟨clip n a q, ?_⟩
  have hh := hI _ hq n
  rw [sub_eq_add_neg,← mul_neg,clip_add,clip_mul hf,zero_add] at hh
  have hneg : clip n a (-q) = -clip n a q := by
    unfold clip
    split_ifs <;> simp
  rwa [hneg,mul_neg,← sub_eq_add_neg] at hh

/-- No socle in degree n. -/
def noSocle (I : Ideal (Form R)) (n : ℕ) : Prop :=
  ∀ p : Form R, p.IsHomogeneous n → (∀ i, X i * p ∈ I) → p ∈ I

theorem noSocle_step {x : Fin 3} {a n : ℕ} (hI : gradedIdeal I)
    (hh : f.IsHomogeneous a) (hx : cancellable I (X x)) (hf : cancellable I f)
    (hs : noSocle (adjoinOne I (X x)) (1+n-a)) : noSocle (adjoinOne I f) n := by
  intro p hp hm
  obtain ⟨u,hu⟩ := mem_adjoinOne.mp (hm x)
  let q := clip (1+n) a u
  have he : X x*p - f*q ∈ I := by
    have eq := hI _ hu (1+n)
    rw [sub_eq_add_neg,← mul_neg,clip_add,clip_hom ((isHomogeneous_X _ _).mul hp),
      ite_eq_left (add_zero _),clip_mul hh,zero_add] at eq
    have hneg : clip (1+n) a (-u) = -q := by
      unfold q clip
      split_ifs <;> simp
    rwa [hneg,mul_neg,← sub_eq_add_neg] at eq
  apply cancel_exchange hx he
  apply hs
  · unfold q clip
    split_ifs
    · exact homogeneousComponent_isHomogeneous _ _
    exact isHomogeneous_zero _ _ _
  intro i
  obtain ⟨v,hv⟩ := mem_adjoinOne.mp (hm i)
  apply mem_adjoinOne.mpr
  refine ⟨v,hf _ ?_⟩
  rw [show f*(X i*q-X x*v) = X x*(X i*p-f*v) - X i*(X x*p-f*q) by ring]
  exact I.sub_mem (I.mul_mem_left _ hv) (I.mul_mem_left _ he)

end AlgebraicLifting.Resultants
