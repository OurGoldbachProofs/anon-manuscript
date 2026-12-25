import GraphMatroidExtCore.LatticeCompression

namespace GraphMatroidExt
open MulAction Finset
open scoped Classical

variable {G : Type*} [Group G]

theorem normalizerMass (X : Type*) [Finite X] [MulAction G X] (K : Subgroup G) :
    Nat.card (Subgroup.normalizer (K : Set G)) ∣
      Nat.card {x : X // stabilizer G x = K} * Nat.card K := by
  let N := Subgroup.normalizer (K : Set G)
  let Y := {x : X // stabilizer G x = K}
  let act (g : N) (x : Y) : Y :=
    ⟨g.val • x.val, by
      rw [stabilizer_smul_eq_stabilizer_map_conj, x.property]
      exact Subgroup.mem_normalizer_iff_map_conj_eq.mp g.property⟩
  let _ : MulAction N Y := {
    smul := act
    one_smul := fun x => Subtype.ext (one_smul G x.val)
    mul_smul := fun a b x => Subtype.ext (mul_smul a.val b.val x.val) }
  let _ := Fintype.ofFinite (orbitRel.Quotient N Y)
  change Nat.card N ∣ Nat.card Y * _
  rw [Nat.card_congr (selfEquivSigmaOrbits N Y), Nat.card_sigma, sum_mul]
  apply dvd_sum
  intro i _
  let x := Quotient.out i
  have he : stabilizer N x = K.subgroupOf N := by
    ext a
    change act a x = x ↔ a.val ∈ K
    rw [← x.property]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hc := (stabilizer N x).card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_congr (orbitEquivQuotientStabilizer N x), he]
  rw [he, Nat.card_congr (Subgroup.subgroupOfEquivOfLe
    (show K ≤ N from Subgroup.le_normalizer)).toEquiv] at hc
  exact dvd_of_eq hc

variable {E V : Type*} [Fintype E] [MulAction G E]
def load (B : V → E → ℕ) (y : E → Bool) (v : V) :=
  ∑ e, B v e * (y e).toNat

def fits (B : V → E → ℕ) (ok : V → ℕ → Prop) (y : E → Bool) :=
  ∀ v, ok v (load B y v)

abbrev Sel (B : V → E → ℕ) (ok : V → ℕ → Prop) := {y // fits B ok y}

@[instance_reducible] def shifts (B : V → E → ℕ) (ok : V → ℕ → Prop)
    (stable : ∀ (g : G) y, fits B ok y → fits B ok (fun e => y (g • e))) :
    MulAction G (Sel B ok) where
  smul g y := ⟨fun e => y.val (g⁻¹ • e), stable _ _ y.property⟩
  one_smul y := Subtype.ext (funext fun e => by
    change y.val ((1 : G)⁻¹ • e) = y.val e
    simp)
  mul_smul a b y := Subtype.ext (funext fun e => by
    change y.val ((a*b)⁻¹ • e) = y.val (b⁻¹ • a⁻¹ • e)
    rw [mul_inv_rev,mul_smul])

abbrev Pack (H : Subgroup G) (E : Type*) [MulAction G E] := orbitRel.Quotient H E
def project (H : Subgroup G) (e : E) : Pack H E := Quotient.mk _ e

noncomputable local instance packF (H : Subgroup G) : Fintype (Pack H E) := Fintype.ofFinite _

noncomputable def contracted (B : V → E → ℕ) (H : Subgroup G) (v : V) (t : Pack H E) :=
  ∑ e with project H e = t, B v e

theorem identicalLoads (B : V → E → ℕ) (H : Subgroup G) (y : Pack H E → Bool) (v : V) :
    load (contracted B H) y v = load B (y ∘ project H) v := by
  unfold load contracted
  simp only [sum_mul]
  rw [← sum_fiberwise univ (project H) (fun e => B v e * ((y ∘ project H) e).toNat)]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro e he
  rw [Function.comp_apply,(mem_filter.mp he).2]

theorem quotaMark (B : V → E → ℕ) (ok : V → ℕ → Prop)
    (stable : ∀ (g : G) y, fits B ok y → fits B ok (fun e => y (g • e))) (H : Subgroup G) :
    let _ := shifts B ok stable
    mark (Sel B ok) H = (Nat.card (Sel (contracted B H) ok) : ℤ) := by
  let _ := shifts B ok stable
  let Z := {y : Sel B ok // H ≤ stabilizer G y}
  have invariant (y : Z) (e f : E) (h : orbitRel H E e f) : y.val.val e = y.val.val f := by
    obtain ⟨a,rfl⟩ := orbitRel_apply.mp h
    have h' : (a.val)⁻¹ • y.val = y.val := y.property (H.inv_mem a.property)
    have he := congrFun (congrArg Subtype.val h') f
    change y.val.val ((a.val)⁻¹⁻¹ • f) = _ at he
    rw [inv_inv] at he
    exact he
  let down (y : Z) : Pack H E → Bool := Quotient.lift y.val.val (invariant y)
  have hd (y : Z) : fits (contracted B H) ok (down y) := by
    intro v
    rw [identicalLoads]
    exact y.val.property v
  have hu (y : Sel (contracted B H) ok) : fits B ok (y.val ∘ project H) := by
    intro v
    rw [← identicalLoads]
    exact y.property v
  let up (y : Sel (contracted B H) ok) : Z := ⟨⟨_,hu y⟩, by
    intro a ha
    apply Subtype.ext
    funext e
    apply congrArg y.val
    exact Quotient.sound (orbitRel_apply.mpr ⟨⟨a⁻¹,H.inv_mem ha⟩,rfl⟩)⟩
  let eqv : Z ≃ Sel (contracted B H) ok := {
    toFun y := ⟨_,hd y⟩
    invFun := up
    left_inv _ := rfl
    right_inv y := Subtype.ext (funext fun q => Quotient.inductionOn q (fun _ => rfl)) }
  exact congrArg (fun n : ℕ => (n : ℤ)) (Nat.card_congr eqv)

noncomputable local instance subHF (G : Type*) [Group G] [Finite G] :
    Fintype (Subgroup G) := Fintype.ofFinite _
noncomputable local instance subHL (G : Type*) [Group G] [Finite G] :
    LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder

theorem quotaLattice [Finite G] (B : V → E → ℕ) (ok : V → ℕ → Prop)
    (stable : ∀ (g : G) y, fits B ok y → fits B ok (fun e => y (g • e))) :
    ∃ k : ℕ, (Nat.card (Sel B ok) : ℤ) +
      (∑ H ∈ univ.erase (⊥ : Subgroup G), IncidenceAlgebra.mu ℤ ⊥ H *
        (Nat.card (Sel (contracted B H) ok) : ℤ)) = Nat.card G * (k : ℤ) := by
  let _ := shifts B ok stable
  have h := latticeCompression (Sel B ok) G
  simp_rw [quotaMark B ok stable] at h
  exact h

end GraphMatroidExt
