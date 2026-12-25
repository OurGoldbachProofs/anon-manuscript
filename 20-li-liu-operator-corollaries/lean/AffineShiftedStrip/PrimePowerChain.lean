import AffineShiftedStrip.KlLocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace AffineShiftedStrip.Kloosterman
open Finset
open scoped Classical
noncomputable section

/-- A tower of quotient maps, including the trivial quotient at level zero. -/
structure Tower {O : Type} [CommRing O] (p : O) (q : ℕ) (S : ℕ → Type)
    [∀ e, CommRing (S e)] [∀ e, Fintype (S e)] where
  hp : Prime p
  hq : 0 < q
  red : ∀ e, O →+* S e
  onto : ∀ e, Function.Surjective (red e)
  kernel : ∀ e x, red e x = 0 ↔ p ^ e ∣ x
  size : ∀ e, Fintype.card (S e) = q^e

namespace Tower
variable {O : Type} [CommRing O] {p : O} {q : ℕ}
    {S : ℕ → Type} [∀ e, CommRing (S e)] [∀ e, Fintype (S e)]

def depth (p : O) (e : ℕ) (x : O) := Nat.findGreatest (fun i => p^i ∣ x) e

theorem depth_iff (e i : ℕ) (x : O) :
    i ≤ depth p e x ↔ i ≤ e ∧ p^i ∣ x := by
  refine ⟨fun h => ⟨h.trans (Nat.findGreatest_le e), (pow_dvd_pow p h).trans ?_⟩,
    fun h => Nat.le_findGreatest h.1 h.2⟩
  exact Nat.findGreatest_spec (P:=fun i => p^i ∣ x) (Nat.zero_le e) (by simp : p^0 ∣ x)

theorem depth_mul [IsDomain O] (hp : Prime p) (e : ℕ) (x y : O) :
    depth p e (x*y) = min e (depth p e x + depth p e y) := by
  let i := depth p e x
  let j := depth p e y
  have hx := (depth_iff (p:=p) e i x).mp le_rfl
  have hy := (depth_iff (p:=p) e j y).mp le_rfl
  have h := (depth_iff (p:=p) e _ (x*y)).mp le_rfl
  refine le_antisymm ?_ ((depth_iff _ _ _).mpr ⟨min_le_left _ _,
    (pow_dvd_pow _ (min_le_right e (i+j))).trans ?_⟩)
  · refine le_min h.1 ?_
    by_contra! bad
    change i+j < _ at bad
    obtain ⟨u,hu⟩ := hx.2
    obtain ⟨v,hv⟩ := hy.2
    have d := (pow_dvd_pow p bad).trans h.2
    rw [hu,hv,pow_succ,pow_add,mul_mul_mul_comm (p^i) u,
      mul_dvd_mul_iff_left (mul_ne_zero (pow_ne_zero _ hp.ne_zero)
        (pow_ne_zero _ hp.ne_zero))] at d
    rcases hp.dvd_or_dvd d with d | d
    · have k := (depth_iff (p:=p) e (i+1) x).mpr
        ⟨by omega, by rw [hu,pow_succ]; exact mul_dvd_mul_left _ d⟩
      exact (Nat.not_succ_le_self i) k
    · have k := (depth_iff (p:=p) e (j+1) y).mpr
        ⟨by omega, by rw [hv,pow_succ]; exact mul_dvd_mul_left _ d⟩
      exact (Nat.not_succ_le_self j) k
  rw [pow_add]
  exact mul_dvd_mul hx.2 hy.2

variable (D : Tower p q S)

def rep (e : ℕ) : S e → O := Function.surjInv (D.onto e)

theorem rep_eq (e : ℕ) (x : S e) : D.red e (D.rep e x) = x := Function.surjInv_eq (D.onto e) _

def val (e : ℕ) (x : S e) := depth p e (D.rep e x)

theorem val_red (e : ℕ) (x : O) : D.val e (D.red e x) = depth p e x := by
  have h : p^e ∣ D.rep e (D.red e x) - x := by rw [← D.kernel,map_sub,D.rep_eq,sub_self]
  have he (i : ℕ) : i ≤ D.val e (D.red e x) ↔ i ≤ depth p e x := by
    rw [val,depth_iff,depth_iff]
    refine and_congr_right fun hi => ?_
    have hd := (pow_dvd_pow p hi).trans h
    exact ⟨fun h₁ => by simpa using dvd_sub h₁ hd, fun h₂ => by simpa using dvd_add hd h₂⟩
  exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)

theorem detects (e : ℕ) (x : S e) : D.val e x = e ↔ x = 0 := by
  obtain ⟨x,rfl⟩ := D.onto e x
  rw [val_red,D.kernel,le_antisymm_iff,depth_iff]
  simp [depth,Nat.findGreatest_le]

variable [IsDomain O]

theorem shift_eq (e i : ℕ) (hi : i ≤ e) (x y : O) :
    D.red e (p^i*x) = D.red e (p^i*y) ↔ D.red (e-i) x = D.red (e-i) y := by
  rw [← sub_eq_zero,← map_sub,D.kernel,← mul_sub,← sub_eq_zero (a := D.red (e-i) x),
    ← map_sub,D.kernel,show p^e = p^i * p^(e-i) by rw [← pow_add,Nat.add_sub_of_le hi]]
  exact mul_dvd_mul_iff_left (pow_ne_zero i D.hp.ne_zero)

theorem count (e i : ℕ) (hi : i ≤ e) : #{x : S e | i ≤ D.val e x} = q^(e-i) := by
  rw [← D.size,← card_univ]
  symm
  refine card_bij (fun x _ => D.red e (p^i * D.rep (e-i) x)) ?_ ?_ ?_
  · intro x _
    exact mem_filter.mpr ⟨mem_univ _, by rw [val_red,depth_iff]; exact ⟨hi,dvd_mul_right _ _⟩⟩
  · intro x _ y _ hx
    rwa [D.shift_eq e i hi,D.rep_eq,D.rep_eq] at hx
  · intro x hx
    obtain ⟨y,hy⟩ := ((depth_iff (p:=p) e i (D.rep e x)).mp (mem_filter.mp hx).2).2
    refine ⟨D.red (e-i) y,mem_univ _,?_⟩
    exact ((D.shift_eq e i hi _ _).mpr (D.rep_eq _ _)).trans (by rw [← hy,D.rep_eq])

def chain (e : ℕ) : Chain (S e) where
  e := e
  q := q
  hq := D.hq
  size := D.size e
  v := D.val e
  zero := (D.detects e 0).mpr rfl
  mul := by
    intro x y
    obtain ⟨x,rfl⟩ := D.onto e x
    obtain ⟨y,rfl⟩ := D.onto e y
    rw [← map_mul,val_red,val_red,val_red,depth_mul D.hp]
  count := D.count e

theorem power_val (e i : ℕ) (hi : i ≤ e) : (D.chain e).v (D.red e (p^i)) = i := by
  change D.val _ _ = _
  rw [D.val_red]
  refine le_antisymm (le_of_not_gt fun h => ?_) ((depth_iff _ _ _).mpr ⟨hi,dvd_refl _⟩)
  have d := ((depth_iff (p:=p) e (i+1) (p^i)).mp h).2
  rw [pow_succ] at d
  exact D.hp.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left
    (pow_ne_zero i D.hp.ne_zero)).mp (by simpa using d : p^i*p ∣ p^i*1)))

end Tower

def ternaryTower : Tower (3:ℤ) 3 (fun e => ZMod (3^e)) where
  hp := Int.prime_three
  hq := by decide
  red := fun _ => Int.castRingHom _
  onto := fun _ => ZMod.intCast_surjective
  kernel := by
    intro e x
    simpa using ZMod.intCast_zmod_eq_zero_iff_dvd x (3^e)
  size := fun _ => ZMod.card _

end
end AffineShiftedStrip.Kloosterman
