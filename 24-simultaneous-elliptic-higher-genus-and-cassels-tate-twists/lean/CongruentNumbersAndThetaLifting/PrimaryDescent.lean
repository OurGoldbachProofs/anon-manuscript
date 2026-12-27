module
public import CongruentNumbersAndThetaLifting.MonskyCertificates

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CongruentNumbersAndThetaLifting

variable {V A : Type} [AddCommGroup V] [AddCommGroup A]

theorem elementary_group (G : Type) [AddCommGroup G] [Finite G] {n : ℕ}
    (exp : ∀ x : G, (2:ℕ) • x = 0) (card : Nat.card G = 2^n) :
    Nonempty (G ≃+ (Fin n → ZMod 2)) := by
  let : Module (ZMod 2) G := AddCommGroup.zmodModule exp
  let B := Module.finBasis (ZMod 2) G
  have h := Nat.card_congr B.equivFun.toEquiv
  change Nat.card G = Nat.card (Fin (Module.finrank (ZMod 2) G) → ZMod 2) at h
  rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod,card] at h
  have hr := Nat.pow_right_injective (by decide : 2 ≤ 2) h.symm
  exact ⟨(Module.finBasisOfFinrankEq (ZMod 2) G hr).equivFun.toAddEquiv⟩

theorem kill_two (a : A) :
    a ∈ AddSubgroup.torsionBy A 2 ↔ (2:ℕ) • a = 0 := by
  change (↑(2:ℕ):ℤ) • a = 0 ↔ _
  rw [natCast_zsmul]

/-- Radicals here are on the pure Selmer space. Divisible classes pair
trivially with exponent-two classes by bilinearity on the full group. -/
structure DescentData (V A : Type) [AddCommGroup V] [AddCommGroup A] (r : ℕ) where
  kummer : V →+ A
  image : kummer.range = AddSubgroup.torsionBy A 2
  kernel : Nat.card kummer.ker = 2^r
  ct : V →+ (V →+ ZMod 2)
  descent : ∀ v a, kummer v = (2:ℕ) • a → ct v = 0

variable {r t : ℕ}

theorem kernel_le_radical (D : DescentData V A r) : D.kummer.ker ≤ D.ct.ker := by
  intro x hx
  apply D.descent x 0
  rw [smul_zero]
  exact hx

theorem primary_exponent_two (D : DescentData V A r) (eq : D.kummer.ker = D.ct.ker) :
    AddCommGroup.primaryComponent A 2 = AddSubgroup.torsionBy A 2 := by
  have step (a : A) (ha : (2:ℕ) • (2 • a) = 0) : (2:ℕ) • a = 0 := by
    have hr : (2:ℕ) • a ∈ D.kummer.range := by rw [D.image,kill_two]; exact ha
    obtain ⟨v,hv⟩ := AddMonoidHom.mem_range.mp hr
    have hrad : v ∈ D.ct.ker := D.descent v a hv
    rw [← eq] at hrad
    exact hv.symm.trans (AddMonoidHom.mem_ker.mp hrad)
  ext a
  rw [kill_two,AddCommGroup.mem_primaryComponent]
  constructor
  · rintro ⟨k,hk⟩
    induction k generalizing a with
    | zero => simp at hk; simp [hk]
    | succ k ih =>
      rw [pow_succ,mul_smul] at hk
      exact step a (ih _ hk)
  · exact fun h => ⟨1,by simpa using h⟩

theorem primary_classification [Finite V] [Finite A] (D : DescentData V A r)
    (rad : Nat.card D.ct.ker ≤ 2^r) {s : ℕ} (sizeV : Nat.card V = 2^(s+r)) :
    Nonempty (AddCommGroup.primaryComponent A 2 ≃+ (Fin s → ZMod 2)) := by
  have eq := AddSubgroup.eq_of_le_of_card_ge (kernel_le_radical D) (D.kernel ▸ rad)
  rw [primary_exponent_two D eq]
  apply elementary_group
  · intro x
    apply Subtype.ext
    exact (kill_two _).mp x.property
  · have h := D.kummer.ker.card_eq_card_quotient_mul_card_addSubgroup
    have e := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange D.kummer).toEquiv
    rw [e,D.kernel,sizeV,pow_add] at h
    rw [← D.image]
    exact Nat.eq_of_mul_eq_mul_right (by positivity) h.symm

theorem rank_one_primary [Finite V] [Finite A] (D : DescentData V A r)
    (pos : 0 < r) (sizeV : Nat.card V = 2^(2*t+1)) (rad : Nat.card D.ct.ker = 2) :
    r = 1 ∧ Nonempty (AddCommGroup.primaryComponent A 2 ≃+ (Fin (2*t) → ZMod 2)) := by
  have h := AddSubgroup.card_le_of_le (kernel_le_radical D)
  rw [D.kernel,rad] at h
  have hle := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (show 2^r ≤ 2^1 by simpa using h)
  have e : r = 1 := by omega
  subst r
  exact ⟨rfl, primary_classification D (by rw [rad]; decide) sizeV⟩

theorem trivial_pure [Finite V] (D : DescentData V A r) (hs : Nat.card V = 1) :
    r = 0 ∧ AddSubgroup.torsionBy A 2 = ⊥ := by
  have := (Nat.card_eq_one_iff_unique.mp hs).1
  have h : Nat.card D.kummer.ker = 1 := Nat.card_eq_one_iff_unique.mpr
    ⟨inferInstance,inferInstance⟩
  rw [D.kernel] at h
  refine ⟨Nat.pow_right_injective (by decide : 2 ≤ 2) (h.trans (pow_zero _).symm),?_⟩
  rw [← D.image]
  apply le_bot_iff.mp
  intro a ha
  obtain ⟨x,rfl⟩ := AddMonoidHom.mem_range.mp ha
  rw [Subsingleton.elim x 0,map_zero]
  exact zero_mem _

/-- In the old decomposition into the rational torsion image and
inertia kernel, the new pairing is the orthogonal sum below. -/
def hyperbolic (x y : ZMod 2 × ZMod 2) : ZMod 2 := x.1*y.2 + x.2*y.1

def extendPairing {W : Type} (C : W → W → ZMod 2) (x y : (ZMod 2 × ZMod 2) × W) :=
  hyperbolic x.1 y.1 + C x.2 y.2

theorem extend_radical {W : Type} (C : W → W → ZMod 2)
    (x : (ZMod 2 × ZMod 2) × W) :
    (∀ y, extendPairing C x y = 0) ↔ x.1 = 0 ∧ ∀ w, C x.2 w = 0 := by
  constructor
  · intro h
    have h0 (w : W) : C x.2 w = 0 := by simpa [extendPairing,hyperbolic] using h (0,w)
    have p := h ((0,1),x.2)
    have q := h ((1,0),x.2)
    simp [extendPairing,hyperbolic,h0] at p q
    exact ⟨Prod.ext p q,h0⟩
  · rintro ⟨hx,h⟩ y
    simp [extendPairing,hyperbolic,hx,h]

def planeForm : (k : ℕ) → (Fin k → ZMod 2 × ZMod 2) →
    (Fin k → ZMod 2 × ZMod 2) → ZMod 2 :=
  fun _ x y => ∑ i, hyperbolic (x i) (y i)

theorem all_planes (k : ℕ) (x : Fin k → ZMod 2 × ZMod 2)
    (h : ∀ y, planeForm k x y = 0) : x = 0 := by
  funext i
  have e (z : ZMod 2 × ZMod 2) : hyperbolic (x i) z = 0 := by
    have f := h (fun j => if i = j then z else 0)
    simpa [planeForm, apply_ite (hyperbolic _), show ∀ a, hyperbolic a 0 = 0 by
      intro a; simp [hyperbolic]] using f
  exact Prod.ext (by simpa [hyperbolic] using e (0,1)) (by simpa [hyperbolic] using e (1,0))

#print axioms elementary_group
#print axioms kill_two
#print axioms kernel_le_radical
#print axioms primary_exponent_two
#print axioms primary_classification
#print axioms rank_one_primary
#print axioms trivial_pure
#print axioms extend_radical
#print axioms all_planes

end CongruentNumbersAndThetaLifting
