import SelmerDescent.Sixteenth
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.SeventhBit
open Finset

def gen : (ZMod 128)ˣ := ⟨3,43,by decide,by decide⟩
def phase (t : ℤ) : ZMod 128 := ↑(gen ^ t)
def pm (x y : ZMod 128) : Prop := x = y ∨ x = -y

lemma phase_add (s t : ℤ) : phase (s+t) = phase s * phase t := by
  simp [phase,zpow_add]

lemma periodic (n : ℤ) : phase n = phase (n % 32) := by
  have h : gen^(32:ℤ)=1 := by decide
  calc
    phase n = phase (n%32 + 32*(n/32)) := by rw [Int.emod_add_mul_ediv]
    _ = _ := by rw [phase_add]; simp [phase,zpow_mul,h]

lemma trivial_iff (n : ℤ) : pm (phase n) 1 ↔ 32 ∣ n := by
  have tab : ∀ j : Fin 32, (phase j.val = 1 ∨ phase j.val = -1) ↔ j.val = 0 := by
    decide
  let j : Fin 32 := ⟨(n%32).toNat,by omega⟩
  have e : n%32=(j.val:ℤ) := by unfold j; simp only; omega
  rw [periodic,e,pm,tab]
  omega

lemma combine {x y u v : ZMod 128} (hx : pm x u) (hy : pm y v) :
    pm (x*y) (u*v) := by
  rcases hx with h|h <;> rcases hy with k|k <;> simp [h,k,pm]

def liftBit (z : ℤ) : ℤ :=
  if z%128 = 21 ∨ z%128 = 107 ∨ z%128 = 61 ∨ z%128 = 67 then 65*z else z

def correct (x : ℤ) := liftBit (Sixteenth.correct x)

lemma lift_residue (z : ℤ) (hz : z%2=1) (s : ℤ) (hs : s=1 ∨ s= -1)
    (he : Sixteenth.logOdd z = (s : ZMod 16)) :
    pm (liftBit z) (phase s) := by
  have ht : ∀ i : Fin 64, ∀ j : Bool, let e : ℤ := if j then 1 else -1
      let x := 2*(i.val:ℤ)+1
      Sixteenth.logOdd x = (e:ZMod 16) →
      (liftBit x : ZMod 128) = phase e ∨ (liftBit x : ZMod 128) = -phase e := by decide
  have el : Sixteenth.logOdd (z%128) = (s:ZMod 16) := by
    rw [Sixteenth.reduce (z%128), show z%128%64=z%64 by omega, ← Sixteenth.reduce, he]
  have cl : (liftBit z : ZMod 128) = (liftBit (z%128) : ZMod 128) := by
    have k : (↑(z%128) : ZMod 128) = (z:ZMod 128) := by
      rw [ZMod.intCast_eq_intCast_iff]
      exact Int.mod_modEq _ _
    unfold liftBit
    simp only [Int.emod_emod, apply_ite Int.cast, Int.cast_mul, k]
  let i : Fin 64 := ⟨(z%128).toNat/2,by omega⟩
  have ei : z%128=2*(i.val:ℤ)+1 := by unfold i; simp only; omega
  rw [cl,ei]
  rw [ei] at el
  rcases hs with rfl|rfl
  · exact ht i true el
  · exact ht i false el

lemma signed_factor (x q n : ℤ) (hq : q%16=9) (eq : q=x*x+16*n) :
    pm (correct x) (phase ((if q%32=9 then 1 else -1)*(if n%2=0 then 1 else -1))) := by
  obtain ⟨u,v⟩ := Sixteenth.sign_bit _ _ _ hq eq
  apply lift_residue _ u
  · split_ifs <;> norm_num
  · rw [Int.cast_mul,v]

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
    128 ∣ T ↔ pm (↑(∏ i ∈ S, correct (x i))) 1 := by
  have h := signed_product S (fun i => correct (x i))
    (fun i => (if q%32=9 then 1 else -1)*(if y i%2=0 then 1 else -1))
    (fun i hi => signed_factor _ _ _ hq (eq i hi))
  rw [← mul_sum] at h
  have swap (z w : ZMod 128) (e : pm z w) : pm z 1 ↔ pm w 1 := by
    rcases e with rfl|rfl
    · rfl
    · simp only [pm, neg_eq_iff_eq_neg, neg_neg, or_comm]
  rw [swap _ _ h,trivial_iff]
  split <;> simp only [one_mul,neg_mul,dvd_neg] <;> omega

end SelmerDescent.SeventhBit
