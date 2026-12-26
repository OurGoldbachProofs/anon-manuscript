import TwistCompatibility.Elliptic.Dyadic.Reduction
import TwistCompatibility.Elliptic.Normalization

noncomputable section
namespace TwistCompatibility.Elliptic.Dyadic
open Boundary (Codes profile dyadic adjoin units)
open Normalized (tail tail_valid)

/-- The second coordinate stores t minus one and the third stores
(u minus one) divided by two. -/
def typeIndex : (Fin 2 × Fin 7 × Fin 4) ≃ Fin 56 where
  toFun a := ⟨28*a.1.val + 4*a.2.1.val + a.2.2.val,by omega⟩
  invFun i := (⟨i.val/28,by omega⟩,⟨i.val/4%7,by omega⟩,⟨i.val%4,by omega⟩)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- Order zero gives real line 1 for a negative twist, order one gives
line 3. For positive twists both give line 2. -/
def orderedIndex : (Fin 56 × Fin 2) ≃ Fin 112 where
  toFun a := ⟨2*a.1.val+a.2.val,by omega⟩
  invFun i := (⟨i.val/2,by omega⟩,⟨i.val%2,by omega⟩)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def layer (i : Fin 56) (d : Nat) : Codes :=
  dyadic (i.val/28) (i.val/4%7+1) (2*(i.val%4)+1) d

theorem generation (a : Fin 2 × Fin 7 × Fin 4) (d : Nat) :
    layer (typeIndex a) d =
      dyadic a.1.val (a.2.1.val+1) (2*a.2.2.val+1) d := by
  have hh := typeIndex.symm_apply_apply a
  rw [layer,show (typeIndex a).val/28 = a.1.val from
      congrArg (fun x => x.1.val) hh,
    show (typeIndex a).val/4%7 = a.2.1.val from congrArg (fun x => x.2.1.val) hh,
    show (typeIndex a).val%4 = a.2.2.val from congrArg (fun x => x.2.2.val) hh]

theorem lines (j : Fin 56) (o : Fin 2) :
    profile (orderedIndex (j,o)).val =
      [128,64+128*o.val].flatMap (fun a => (units.map (layer j)).map (adjoin a)) := by
  change profile (2*j.val+o.val) = _
  rw [profile,show (2*j.val+o.val)/56 = j.val/28 by omega,
    show (2*j.val+o.val)/8 = j.val/4 by omega,show (2*j.val+o.val)/2 = j.val by omega,
    show (2*j.val+o.val)%2 = o.val by omega]
  rfl

def classify (v : Fin 2) (t : Nat) (ht : 0 < t) (u : ℤ) : Fin 56 :=
  typeIndex (v,⟨tail t-1,by have := tail_valid t ht; omega⟩,
    ⟨representative u/2,by unfold representative; omega⟩)

theorem table_of_units (v : Fin 2) {t : Nat} {u d : ℤ} (ht : 0 < t)
    (hu : Odd u) (hd : Odd d) :
    (unboundedGenerators v.val t u d).foldr adjoin [0] =
      layer (classify v t ht u) (representative d) := by
  have hu' := (unit_rep hu).1
  have h := (tail_valid t ht).1
  have he : 2*(representative u/2)+1 = representative u := by
    simp only [units,List.mem_cons,List.not_mem_nil,or_false] at hu'
    omega
  rw [reduction v.isLt ht hu hd,classify,generation]
  simp only [Nat.sub_add_cancel h,he]
  rfl

theorem same_tail {t n : Nat} (ht : 6 ≤ t) (hn : 6 ≤ n) (v : Fin 2) (u : ℤ) :
    classify v t (by omega) u = classify v n (by omega) u ↔ t%2 = n%2 := by
  rw [classify,classify,EmbeddingLike.apply_eq_iff_eq]
  simp only [Prod.mk.injEq,Fin.mk.injEq,tail,ite_eq_right (Nat.not_lt.mpr ht),
    ite_eq_right (Nat.not_lt.mpr hn),true_and,and_true]
  omega

/-- The exact normalized curve profile uses this type index and the real
order forced by the two positive root distances. -/
theorem normalized (E : Normalized.Curve) :
    orderedIndex (classify ⟨E.ν,by unfold Normalized.Curve.ν; omega⟩
      (E.depth 2-E.other 2) (Nat.sub_pos_of_lt E.deeper) E.u,
      if E.H < E.K then 1 else 0) = E.profile := by
  have hu : E.u < 8 := Nat.mod_lt _ (by decide)
  have he : representative (E.u:ℤ) = E.u := by unfold representative; omega
  apply Fin.ext
  simp only [orderedIndex,classify,typeIndex,Equiv.coe_fn_mk,he,Normalized.Curve.profile,
    Normalized.Curve.t]
  split <;> simp only [Fin.val_one,Fin.val_zero] <;> omega

end TwistCompatibility.Elliptic.Dyadic
