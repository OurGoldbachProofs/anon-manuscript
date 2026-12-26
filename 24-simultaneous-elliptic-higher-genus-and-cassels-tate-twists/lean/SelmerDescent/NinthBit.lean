import SelmerDescent.EighthBit
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.NinthBit
open Finset

def gen : (ZMod 512)ˣ := ⟨3,171,by decide,by decide⟩
def phase (t : ℤ) : ZMod 512 := ↑(gen ^ t)
def pm (x y : ZMod 512) : Prop := x = y ∨ x = -y

lemma phase_add (s t : ℤ) : phase (s+t) = phase s * phase t := by
  simp [phase,zpow_add]

lemma periodic (n : ℤ) : phase n = phase (n % 128) := by
  have h : gen^(128:ℤ)=1 := by decide
  calc
    phase n = phase (n%128 + 128*(n/128)) := by rw [Int.emod_add_mul_ediv]
    _ = _ := by rw [phase_add]; simp [phase,zpow_mul,h]

lemma trivial_iff (n : ℤ) : pm (phase n) 1 ↔ 128 ∣ n := by
  have tab : ∀ j : Fin 128, (phase j.val = 1 ∨ phase j.val = -1) ↔ j.val = 0 := by
    decide
  let j : Fin 128 := ⟨(n%128).toNat,by omega⟩
  have e : n%128=(j.val:ℤ) := by unfold j; simp only; omega
  rw [periodic,e,pm,tab]
  omega

lemma combine {x y u v : ZMod 512} (hx : pm x u) (hy : pm y v) :
    pm (x*y) (u*v) := by
  rcases hx with h|h <;> rcases hy with k|k <;> simp [h,k,pm]

def liftBit (w : ℤ) : ℤ :=
  if w%512 = 85 ∨ w%512 = 427 ∨ w%512 = 253 ∨ w%512 = 259 then 257*w else w

def correct (x : ℤ) := liftBit (EighthBit.correct x)

set_option maxRecDepth 8192 in
lemma lift_residue (z s : ℤ) (hs : s=1 ∨ s= -1)
    (he : EighthBit.pm (z : ZMod 256) (EighthBit.phase s)) :
    pm (liftBit z) (phase s) := by
  have ht : ∀ i : Fin 512, ∀ j : Bool, let e : ℤ := if j then 1 else -1
      let x := (i.val:ℤ)
      ((x:ZMod 256) = EighthBit.phase e ∨ (x:ZMod 256) = -EighthBit.phase e) →
      (liftBit x : ZMod 512) = phase e ∨ (liftBit x : ZMod 512) = -phase e := by
    decide
  have el : (↑(z%512) : ZMod 256) = (z:ZMod 256) := by
    rw [ZMod.intCast_eq_intCast_iff]
    change z%512%256 = z%256
    omega
  have cl : (liftBit z : ZMod 512) = (liftBit (z%512) : ZMod 512) := by
    have k : (↑(z%512) : ZMod 512) = (z:ZMod 512) := by
      rw [ZMod.intCast_eq_intCast_iff]
      exact Int.mod_modEq _ _
    unfold liftBit
    simp only [Int.emod_emod, apply_ite Int.cast, Int.cast_mul, k]
  let i : Fin 512 := ⟨(z%512).toNat,by omega⟩
  have ei : z%512=(i.val:ℤ) := by unfold i; simp only; omega
  rw [cl,ei]
  rw [← el,ei] at he
  rcases hs with rfl|rfl
  · exact ht i true he
  · exact ht i false he

lemma signed_factor (x q n : ℤ) (hq : q%16=9) (eq : q=x*x+16*n) :
    pm (correct x) (phase ((if q%32=9 then 1 else -1)*(if n%2=0 then 1 else -1))) := by
  apply lift_residue
  · split_ifs <;> norm_num
  · exact EighthBit.signed_factor _ _ _ hq eq

variable {ι : Type} (S : Finset ι)

lemma signed_product (x e : ι → ℤ) (h : ∀ i ∈ S, pm (x i) (phase (e i))) :
    pm (↑(∏ i ∈ S, x i)) (phase (∑ i ∈ S, e i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pm,phase]
  | @insert a S ha ih =>
    rw [prod_insert ha,sum_insert ha,Int.cast_mul,phase_add]
    exact combine (h _ (mem_insert_self ..)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem criterion (x y : ι → ℤ) (q T : ℤ) (hq : q%16 = 9)
    (eq : ∀ i ∈ S, q = x i * x i + 16 * y i)
    (count : T = 4 * ∑ i ∈ S, if y i % 2 = 0 then (1 : ℤ) else -1) :
    512 ∣ T ↔ pm (↑(∏ i ∈ S, correct (x i))) 1 := by
  have h := signed_product S (fun i => correct (x i))
    (fun i => (if q%32=9 then 1 else -1)*(if y i%2=0 then 1 else -1))
    (fun i hi => signed_factor _ _ _ hq (eq i hi))
  rw [← mul_sum] at h
  have swap (z w : ZMod 512) (e : pm z w) : pm z 1 ↔ pm w 1 := by
    rcases e with rfl|rfl
    · rfl
    · simp only [pm, neg_eq_iff_eq_neg, neg_neg, or_comm]
  rw [swap _ _ h,trivial_iff]
  split <;> simp only [one_mul,neg_mul,dvd_neg] <;> omega

end SelmerDescent.NinthBit
