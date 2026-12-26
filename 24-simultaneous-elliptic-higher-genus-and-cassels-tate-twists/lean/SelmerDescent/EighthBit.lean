import SelmerDescent.SeventhBit
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.EighthBit
open Finset

def gen : (ZMod 256)ˣ := ⟨3,171,by decide,by decide⟩
def phase (t : ℤ) : ZMod 256 := ↑(gen ^ t)
def pm (x y : ZMod 256) : Prop := x = y ∨ x = -y

lemma phase_add (s t : ℤ) : phase (s+t) = phase s * phase t := by
  simp [phase,zpow_add]

lemma periodic (n : ℤ) : phase n = phase (n % 64) := by
  have h : gen^(64:ℤ)=1 := by decide
  calc
    phase n = phase (n%64 + 64*(n/64)) := by rw [Int.emod_add_mul_ediv]
    _ = _ := by rw [phase_add]; simp [phase,zpow_mul,h]

lemma trivial_iff (n : ℤ) : pm (phase n) 1 ↔ 64 ∣ n := by
  have tab : ∀ j : Fin 64, (phase j.val = 1 ∨ phase j.val = -1) ↔ j.val = 0 := by
    decide
  let j : Fin 64 := ⟨(n%64).toNat,by omega⟩
  have e : n%64=(j.val:ℤ) := by unfold j; simp only; omega
  rw [periodic,e,pm,tab]
  omega

lemma combine {x y u v : ZMod 256} (hx : pm x u) (hy : pm y v) :
    pm (x*y) (u*v) := by
  rcases hx with h|h <;> rcases hy with k|k <;> simp [h,k,pm]

def liftBit (w : ℤ) : ℤ :=
  if w%256 = 43 ∨ w%256 = 213 ∨ w%256 = 125 ∨ w%256 = 131 then 129*w else w

def correct (x : ℤ) := liftBit (SeventhBit.correct x)

set_option maxRecDepth 4096 in
lemma lift_residue (z s : ℤ) (hs : s=1 ∨ s= -1)
    (he : SeventhBit.pm (z : ZMod 128) (SeventhBit.phase s)) :
    pm (liftBit z) (phase s) := by
  have ht : ∀ i : Fin 256, ∀ j : Bool, let e : ℤ := if j then 1 else -1
      let x := (i.val:ℤ)
      ((x:ZMod 128) = SeventhBit.phase e ∨ (x:ZMod 128) = -SeventhBit.phase e) →
      (liftBit x : ZMod 256) = phase e ∨ (liftBit x : ZMod 256) = -phase e := by
    decide
  have el : (↑(z%256) : ZMod 128) = (z:ZMod 128) := by
    rw [ZMod.intCast_eq_intCast_iff]
    change z%256%128 = z%128
    omega
  have cl : (liftBit z : ZMod 256) = (liftBit (z%256) : ZMod 256) := by
    have k : (↑(z%256) : ZMod 256) = (z:ZMod 256) := by
      rw [ZMod.intCast_eq_intCast_iff]
      exact Int.mod_modEq _ _
    unfold liftBit
    simp only [Int.emod_emod, apply_ite Int.cast, Int.cast_mul, k]
  let i : Fin 256 := ⟨(z%256).toNat,by omega⟩
  have ei : z%256=(i.val:ℤ) := by unfold i; simp only; omega
  rw [cl,ei]
  rw [← el,ei] at he
  rcases hs with rfl|rfl
  · exact ht i true he
  · exact ht i false he

lemma signed_factor (x q n : ℤ) (hq : q%16=9) (eq : q=x*x+16*n) :
    pm (correct x) (phase ((if q%32=9 then 1 else -1)*(if n%2=0 then 1 else -1))) := by
  apply lift_residue
  · split_ifs <;> norm_num
  · exact SeventhBit.signed_factor _ _ _ hq eq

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
    256 ∣ T ↔ pm (↑(∏ i ∈ S, correct (x i))) 1 := by
  have h := signed_product S (fun i => correct (x i))
    (fun i => (if q%32=9 then 1 else -1)*(if y i%2=0 then 1 else -1))
    (fun i hi => signed_factor _ _ _ hq (eq i hi))
  rw [← mul_sum] at h
  have swap (z w : ZMod 256) (e : pm z w) : pm z 1 ↔ pm w 1 := by
    rcases e with rfl|rfl
    · rfl
    · simp only [pm, neg_eq_iff_eq_neg, neg_neg, or_comm]
  rw [swap _ _ h,trivial_iff]
  split <;> simp only [one_mul,neg_mul,dvd_neg] <;> omega

end SelmerDescent.EighthBit
