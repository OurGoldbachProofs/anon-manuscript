import K3TranscendentalBrauerAndZeroCycles.ExtensionPairing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace K3TranscendentalBrauerAndZeroCycles

open scoped TensorProduct
open Module

namespace Residue

variable (E : Residue) (F : Type) [Field F] [Algebra ℚ F]

abbrev Fiber := F ⊗[ℚ] E.K

abbrev Above := MaximalSpectrum (E.Fiber F)

abbrev Factor (w : E.Above F) := (E.Fiber F) ⧸ w.asIdeal

def localDegree (w : E.Above F) := finrank F (E.Factor F w)

local instance artinian : IsArtinianRing (E.Fiber F) := IsArtinianRing.of_finite F _

local instance finiteAbove : Fintype (E.Above F) := Fintype.ofFinite _

theorem factor_field (w : E.Above F) : IsField (E.Factor F w) := by
  let _ := Ideal.Quotient.field w.asIdeal
  exact Field.toIsField _

theorem localDegree_pos (w : E.Above F) : 0 < E.localDegree F w := finrank_pos

/-- The residue extension is separable, hence its base change is reduced.
The maximal spectrum labels its field factors, including at infinity. -/
theorem sum_local_degree : ∑ w, E.localDegree F w = E.dim := by
  let _ := Algebra.FormallyUnramified.of_isSeparable ℚ E.K
  let _ : IsReduced (E.Fiber F) := Algebra.FormallyUnramified.isReduced_of_field F _
  let e := (IsArtinianRing.equivPi (E.Fiber F)).restrictScalars F
  have h := e.toLinearEquiv.finrank_eq
  rw [finrank_pi_fintype] at h
  exact h.symm.trans finrank_baseChange

def numberAbove := Fintype.card (E.Above F)

def enumerateAbove : Fin (E.numberAbove F) ≃ E.Above F := (Fintype.equivFin _).symm

theorem total_dim : ∑ i, E.localDegree F (E.enumerateAbove F i) = E.dim :=
  (Fintype.sum_equiv (E.enumerateAbove F) _ (E.localDegree F) (fun _ => rfl)).trans
    (E.sum_local_degree F)

/-- Coordinates of a global point map to each residue field of its base change. -/
def specialize (w : E.Above F) : E.K →+* E.Factor F w :=
  (Ideal.Quotient.mk w.asIdeal).comp (Algebra.TensorProduct.includeRight.toRingHom)

end Residue

namespace Splitting

variable {P : Type*} (E : P → Residue)
variable (F : ℕ → Type) [∀ v, Field (F v)] [∀ v, Algebra ℚ (F v)]
variable (S : Finset ℕ) (a : (p : P) → (v : ℕ) → (E p).Above (F v) → Circle)

/-- An evaluation supported on S. Each fibre uses the fields of the
base change, with no degree identity required of the input. -/
def ofBaseChange : Splitting P (fun p => (E p).dim) where
  places := S
  count p v := (E p).numberAbove (F v)
  localDeg p v i := (E p).localDegree (F v) ((E p).enumerateAbove (F v) i)
  positive p v _ := (E p).localDegree_pos (F v) _
  sum_deg p v := (E p).total_dim (F v)
  inv p v i := if v ∈ S then a p v ((E p).enumerateAbove (F v) i) else 0
  support _ _ hv _ := ite_eq_right hv

theorem scales_base_change {b : ℕ → Circle}
    (hb : ∀ v, v ∉ S → b v = 0)
    (ha : ∀ p v, v ∈ S → ∀ w, a p v w = (E p).localDegree (F v) w • b v) :
    (ofBaseChange E F S a).Scales b := by
  intro p v w
  change (if v ∈ S then a p v _ else 0) = (E p).localDegree (F v) _ • b v
  split
  next h => exact ha p v h _
  next h => rw [hb v h,smul_zero]

theorem cycle_base_change {b : ℕ → Circle}
    (hb : ∀ v, v ∉ S → b v = 0)
    (ha : ∀ p v, v ∈ S → ∀ w, a p v w = (E p).localDegree (F v) w • b v)
    (z : ZeroCycle P) :
    (ofBaseChange E F S a).BM_pairing z = degree (fun p => (E p).dim) z • ∑ v ∈ S, b v :=
  (ofBaseChange E F S a).constant_evaluation (scales_base_change E F S a hb ha) z

theorem base_change_obstruction {m c : ℕ} [NeZero m] (hc : m.Coprime c)
    {b : ℕ → Circle} (hb : ∀ v, v ∉ S → b v = 0)
    (ha : ∀ p v, v ∈ S → ∀ w, a p v w = (E p).localDegree (F v) w • b v)
    (hs : ∑ v ∈ S, b v = ↑(c / m : ℚ))
    (hr : ∀ p, ∑ v ∈ S, ∑ i, a p v ((E p).enumerateAbove (F v) i) = 0) :
    m ∣ index (fun p => (E p).dim) ∧
      ∀ z, (m : ℤ) ∣ degree (fun p => (E p).dim) z := by
  apply (ofBaseChange E F S a).obstruction hc (scales_base_change E F S a hb ha) hs
  intro p
  refine Eq.trans ?_ (hr p)
  apply Finset.sum_congr rfl
  intro v hv
  change v ∈ S at hv
  simp only [traceAt,ofBaseChange,ite_eq_left hv]
  rfl

end Splitting

namespace Family

variable {ℓ : ℕ} [Fact ℓ.Prime] (D : Data ℓ) (L : List ℕ)

omit [Fact ℓ.Prime] in
theorem specialize_equation (P : Closed D L) (F : Type) [Field F] [Algebra ℚ F]
    (w : P.E.Above F) :
    (P.E.specialize F w P.x)^ℓ = (rad D L P.j : P.E.Factor F w) := by
  rw [← map_pow,P.equation,map_intCast]

/-- The invariant on each genuine factor of a localized closed point. -/
theorem factor_evaluation (P : Closed D L) (v : ℕ) [Fact v.Prime]
    (w : P.E.Above ℚ_[v]) :
    P.E.localDegree ℚ_[v] w • onBranch D L v P.j =
      P.E.localDegree ℚ_[v] w • (if v = D.r then ↑(L.length / ℓ : ℚ) else 0 : Circle) := by
  let _ := Ideal.Quotient.field w.asIdeal
  exact extension_evaluation D L (v := v) (specialize_equation D L P ℚ_[v] w)

def specializationSum (P : Closed D L) (v : ℕ) (F : Type) [Field F] [Algebra ℚ F] : Circle :=
  ∑ i, P.E.localDegree F (P.E.enumerateAbove F i) • onBranch D L v P.j

theorem sum_restriction (P : Closed D L) (v : ℕ) (F : Type) [Field F] [Algebra ℚ F] :
    specializationSum D L P v F = size D L P • onBranch D L v P.j := by
  rw [specializationSum,← Finset.sum_smul,Residue.total_dim,size]

theorem local_trace (P : Closed D L) (v : ℕ) [Fact v.Prime] :
    specializationSum D L P v ℚ_[v] =
      size D L P • (if v = D.r then ↑(L.length / ℓ : ℚ) else 0 : Circle) := by
  unfold specializationSum
  simp only [factor_evaluation D L P v, ← Finset.sum_smul,Residue.total_dim,size]

theorem global_trace (P : Closed D L) [Fact D.r.Prime] [Fact (mark D P.j).Prime] :
    specializationSum D L P 0 ℝ + specializationSum D L P D.r ℚ_[D.r] +
      specializationSum D L P (mark D P.j) ℚ_[mark D P.j] = 0 := by
  rw [sum_restriction,sum_restriction,sum_restriction,real_evaluation,smul_zero,
    zero_add,← smul_add,branch_reciprocity,smul_zero]

theorem degree_from_trace (P : Closed D L) : ℓ ∣ size D L P * L.length := by
  let _ : Fact D.r.Prime := ⟨D.hr⟩
  let _ : Fact (mark D P.j).Prime := ⟨mark_prime D P.j⟩
  have h := global_trace D L P
  rw [sum_restriction,real_evaluation,smul_zero,zero_add,local_trace,local_trace,
    ite_eq_left rfl,ite_eq_right (mark_distinct D P.j).symm,smul_zero,add_zero,
    ← fraction_nat, ← map_nsmul,nsmul_eq_mul,← Nat.cast_mul,fraction_nat] at h
  exact (fraction_zero ℓ _).mp h

theorem signed_trace_obstruction (h : ¬ℓ ∣ L.length) (z : ZeroCycle (Closed D L)) :
    (ℓ : ℤ) ∣ degree (size D L) z := by
  have hp (P : Closed D L) := ((Fact.out : ℓ.Prime).dvd_mul.mp
    (degree_from_trace D L P)).resolve_right h
  exact dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_index hp))
    ((exists_degree _ _).mp ⟨z,rfl⟩)

end Family
end K3TranscendentalBrauerAndZeroCycles
end

