import CondensedCrown.CrownLayer

noncomputable section
open Finset Module CondensedDeep CondensedDeep.Grass CondensedDeep.Newton
open CondensedAnalytic.OperatorIdeals CondensedAnalytic.OperatorIdeals.C3
open CondensedApex.Projection
open scoped Classical
namespace CondensedCrown.Crown

open Budget
variable {q l k : ℕ} {ι : Type} [Fintype ι]

variable [Fact q.Prime] {U X Y : Type}
  [AddCommGroup U] [Module (ZMod q) U] [Fintype U]
  [AddCommGroup X] [Module (ZMod q) X] [Fintype X]
  [AddCommGroup Y] [Module (ZMod q) Y] [Fintype Y]

variable (h : Large q) (hl : finrank (ZMod q) U = l)
    (hd : finrank (ZMod q) X = d) (hy : finrank (ZMod q) Y = b-d)
    (B : ι → U →ₗ[ZMod q] X) (C : ι → U →ₗ[ZMod q] Y)
    (P : Family q Y) (w : ℕ → ℝ)

open CondensedZenith.Direct (read read_le top delta bounded interchange)
include h hl hd hy

theorem restricted (ht : Joint.tensorConstant ≤ q)
    (htab : Joint.Contract q Y a c n (b-d) (q^s)) (hn : l ≤ n)
    (A : ι → U →ₗ[ZMod q] (X × Y)) :
    Priced q (fun i j => profile q l 0 (finrank (ZMod q) (A i-A j).ker))
      (Degree.expon l 0 0 + (budget l + 14)) := by
  have hp : 2 ≤ (q:ℝ) := by linarith only [h.big]
  have ha : |profile q l 0 0| ≤ Layers.size q l 0 0 := profile_bound hp (Nat.zero_le l) le_rfl
  rw [Degree.size_exact (by linarith : 0 < (q:ℝ)) (Nat.zero_le l)] at ha
  let B' (i : ι) := (LinearMap.fst (ZMod q) X Y).comp (A i)
  let C' (i : ι) := (LinearMap.snd (ZMod q) X Y).comp (A i)
  simp_rw [indicator hl]
  exact (two_blocks h hl hd hy B' C' ht htab hn).scale h.one _ ha

omit hl in
theorem layer (hu : finrank (ZMod q) U = n) (ht : Joint.tensorConstant ≤ q)
    (htab : Joint.Contract q Y a c n (b-d) (q^s))
    (A : ι → U →ₗ[ZMod q] (X × Y)) (hn : l ≤ n) :
    HalfCost (Descent.mean (read A) l (profile q l 0))
      (Fintype.card ι * (q:ℝ)^allocation) := by
  have hp := subspace_count h.primeSize hu hn
  rw [Nat.card_eq_fintype_card] at hp
  have hh : (Fintype.card (Spaces q U l):ℝ) ≤ (q:ℝ)^(1+((l*(n-l):ℕ):ℝ)) := by
    rw [Real.rpow_add (by have := h.one; linarith : 0 < (q:ℝ)),Real.rpow_one,Real.rpow_natCast]
    exact_mod_cast hp.trans (Nat.mul_le_mul_right _ ((by decide : 2 ≤ 3).trans h.primeSize))
  rw [← Real.rpow_natCast]
  have hc := Priced.avg h.one (fun V : Spaces q U l => fun i j => profile q l 0 (read A l V i j))
    (spaces_pos h.primeSize hu hn) hh
    (t := Degree.expon l 0 0 + (budget l + 14))
    (fun V => restricted h V.property hd hy ht htab hn (fun i => (A i).domRestrict V.val))
  refine hc.mono h.one ?_
  have hhl : (l:ℝ) ≤ n := by exact_mod_cast hn
  unfold Degree.expon budget
  linarith only [hhl,Nat.cast_nonneg (α := ℝ) l]

omit hl in
theorem expand [DecidableEq ι] (hu : finrank (ZMod q) U = n) (ht : Joint.tensorConstant ≤ q)
    (htab : Joint.Contract q Y a c n (b-d) (q^s))
    (A : ι → U →ₗ[ZMod q] (X × Y)) (ha : Function.Injective A) :
    HalfCost (eye (ι := ι)) (Descent.factor (n+1) * (Fintype.card ι * (q:ℝ)^allocation)) := by
  have he : eye (ι := ι) = Descent.mean (read A) n (delta n) := (top h.primeSize hu A ha).symm
  rw [he]
  refine Descent.collision _ (by linarith only [h.big] : 2 ≤ (q:ℝ)) _ (fun _ => 0)
    (fun j _ => read_le A j) (by positivity) (fun _ hn => layer h hd hy hu ht htab A hn) ?_
  intro j hj i hi
  exact ⟨delta i,fun z _ => bounded h.primeSize i z,interchange h.primeSize hu A hj hi.le⟩

end CondensedCrown.Crown
