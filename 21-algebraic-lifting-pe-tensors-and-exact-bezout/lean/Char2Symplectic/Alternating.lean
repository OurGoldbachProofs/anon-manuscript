import Char2Symplectic.SymmetricExtra

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Curve
open Matrix Polynomial
variable {ι K : Type} [Fintype ι] [Field K]

def skew {R : Type} [Ring R] (A : Matrix ι ι R) := Aᵀ = -A ∧ ∀ i, A i i = 0

theorem swapPair {A : Matrix ι ι K} (h : skew A) (x y : ι → K) :
    x ⬝ᵥ A *ᵥ y = -(y ⬝ᵥ A *ᵥ x) := by
  rw [dotProduct_mulVec,← mulVec_transpose,h.1,neg_mulVec,neg_dotProduct,dotProduct_comm]

theorem selfPair {A : Matrix ι ι K} (h : skew A) (x : ι → K) : x ⬝ᵥ A *ᵥ x = 0 := by
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
  rw [← Fintype.sum_prod_type (fun p : ι × ι => x p.1 * (A p.1 p.2 * x p.2))]
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ (by simp) (by simp)
  · rintro ⟨i,j⟩ _
    have h' : A j i = -A i j := congrArg (fun M => M i j) h.1
    simp only [Prod.swap,h']; ring
  · rintro ⟨i,j⟩ _ hn he
    have : j = i := congrArg Prod.fst he
    subst j
    exact hn (by simp [h.2])

theorem planeTest {A E : Matrix ι ι K} (ha : skew A) (he : skew E)
    (x y : ι → K) (hx : A *ᵥ x = 0) (hy : A *ᵥ y = 0)
    (hs : ∀ z, A *ᵥ z = 0 → ∃ a b : K, z = a • x + b • y)
    (obs : ∃ v w, v ≠ 0 ∧ A *ᵥ v = 0 ∧ A *ᵥ w + E *ᵥ v = 0) :
    x ⬝ᵥ E *ᵥ y = 0 := by
  obtain ⟨v,w,hv,h1,h2⟩ := obs
  obtain ⟨a,b,rfl⟩ := hs v h1
  have h (u) (hu : A *ᵥ u = 0) : a * (u ⬝ᵥ E *ᵥ x) + b * (u ⬝ᵥ E *ᵥ y) = 0 := by
    have H := congrArg (fun z => u ⬝ᵥ z) h2
    simpa only [dotProduct_add, swapPair ha u w,hu,dotProduct_zero,neg_zero,zero_add,
      mulVec_add,mulVec_smul,dotProduct_smul,smul_eq_mul] using H
  have eq1 := h x hx
  have eq2 := h y hy
  rw [selfPair he,mul_zero,zero_add] at eq1
  rw [selfPair he,mul_zero,add_zero,swapPair he] at eq2
  by_contra hn
  rw [(mul_eq_zero.mp eq1).resolve_right hn,(mul_eq_zero.mp eq2).resolve_right (neg_ne_zero.mpr hn),
    zero_smul,zero_smul,zero_add] at hv
  exact hv rfl

namespace Planes
abbrev I (K : Type) := K × Bool
def bar (i : I K) : I K := (i.1,!i.2)
def sign (i : I K) : K := if i.2 then -1 else 1
omit [Field K] in
@[simp] theorem twice (i : I K) : bar (bar i) = i := by simp [bar]
omit [Field K] in
@[simp] theorem other (i : I K) : bar i ≠ i := by rcases i with ⟨i,b⟩; cases b <;> simp [bar]
@[simp] theorem flip (i : I K) : sign (bar i) = -sign i := by
  rcases i with ⟨i,b⟩; cases b <;> simp [bar,sign]
@[simp] theorem nonzero (i : I K) : sign i ≠ 0 := by unfold sign; split <;> simp

variable [DecidableEq K]

def planes (f : K → K) : Matrix (I K) (I K) K :=
  Matrix.of fun i => Pi.single (bar i) (sign i * f i.1)

def J (K : Type) [Field K] [DecidableEq K] := planes (fun _ : K => 1)

theorem alt (f : K → K) : skew (planes f) := by
  constructor
  · ext i j
    by_cases h : j = bar i
    · subst j
      simp [planes,show (bar i).1 = i.1 from rfl]
    have h' : i ≠ bar j := fun he => h (by rw [he,twice])
    simp [planes,h,h']
  intro i
  simp [planes,Ne.symm (other i)]

variable [Fintype K]
theorem act (f : K → K) (v : I K → K) (i : I K) :
    (planes f *ᵥ v) i = sign i * f i.1 * v (bar i) := by
  change Pi.single (bar i) (sign i * f i.1) ⬝ᵥ v = _
  rw [single_dotProduct]

def edge (a b : I K) (c : K) : Matrix (I K) (I K) K :=
  Matrix.of fun i => (if i = a then Pi.single b c else 0) -
    (if i = b then Pi.single a c else 0)

theorem alternating (T : Matrix (I K) (I K) K[X]) (ht : skew T)
    (h0 : atPoint T 0 = 0) (h1 : atPoint T 1 = J K) :
    ¬ UniversalTest (RingHom.id K) (J K) skew T := by
  classical
  intro h
  have hj : J K ≠ 0 := by
    intro hz
    have he := congrArg (fun M => M (0,false) (bar (0,false))) hz
    simp [J,planes,sign] at he
  obtain ⟨n,U,hn,hU,he,hne⟩ := firstTerm (nonconstant hj h1) h0
  let E := term T n
  have hE : skew E := by
    constructor
    · ext i j
      have hh : T j i = -T i j := congrArg (fun M => M i j) ht.1
      simp [E,term,hh]
    intro i; simp [E,term,ht.2]
  have test (i j : I K) (hij : j.1 ≠ i.1) (t : K) :
      E i (bar i) + t * E i j = 0 := by
    let f := fun x => x - i.1
    let c := sign (bar j) * f j.1 * t
    let A := planes f + edge (bar i) (bar j) c
    have hs : bar i ≠ bar j := fun h => hij (by have e := congrArg Prod.fst h.symm; exact e)
    have hi : i ≠ bar j := fun h => hij (by have e := congrArg Prod.fst h.symm; exact e)
    have hj' : j ≠ bar i := fun h => hij (by have e := congrArg Prod.fst h; exact e)
    have ha : skew A := by
      constructor
      · rw [show A = _ + _ from rfl,transpose_add,(alt f).1,neg_add]
        congr 1
        ext l k
        simp only [edge,transpose_apply,of_apply,Matrix.neg_apply,Pi.sub_apply,ite_apply,Pi.single_apply,Pi.zero_apply]
        split_ifs <;> ring
      intro l
      rw [show A = _ + _ from rfl,Matrix.add_apply,(alt f).2]
      simp only [edge,of_apply,Pi.sub_apply,ite_apply,Pi.single_apply,Pi.zero_apply,zero_add]
      split_ifs <;> ring
    have row (v : I K → K) (l) : (A *ᵥ v) l = sign l * f l.1 * v (bar l) +
        ((if l = bar i then c * v (bar j) else 0) -
         (if l = bar j then c * v (bar i) else 0)) := by
      rw [show A = _ + _ from rfl,add_mulVec,Pi.add_apply,act]
      congr 1
      change ((if l = bar i then Pi.single (bar j) c else 0) -
        (if l = bar j then Pi.single (bar i) c else 0)) ⬝ᵥ v = _
      rw [sub_dotProduct]
      split_ifs <;> simp
    have hf : fails T A := by
      apply h A ha
      intro a
      let l : I K := if i.1 - a = j.1 then j else (i.1 - a,i.2)
      have hl : l.1 = i.1 - a := by unfold l; split <;> simp [*]
      have hl1 : bar j ≠ l := by
        unfold l; split
        · exact other j
        next h => exact fun he => h (congrArg Prod.fst he.symm)
      have hl2 : bar i ≠ l := by
        unfold l; split
        · exact Ne.symm hj'
        intro he
        have := congrArg Prod.snd he
        simp [bar] at this
      apply exists_mulVec_eq_zero_iff.mp
      refine ⟨Pi.single l 1,by simp,?_⟩
      rw [add_mulVec,smul_mulVec]
      funext k
      rw [Pi.add_apply,Pi.smul_apply,row,J,act]
      simp only [Pi.single_eq_of_ne hl1,Pi.single_eq_of_ne hl2,mul_zero,ite_self,sub_zero,add_zero,
        Pi.zero_apply,smul_eq_mul,RingHom.id_apply]
      by_cases hk : bar k = l
      · have he : k.1 = i.1-a := (congrArg Prod.fst hk).trans hl
        rw [hk,Pi.single_eq_same,show f k.1 = -a by unfold f; rw [he]; ring]
        ring
      simp [hk]
    let x := (Pi.single i 1 : I K → K)
    let y := (Pi.single (bar i) 1 + Pi.single j t : I K → K)
    have ji : j ≠ i := fun he => hij (congrArg Prod.fst he)
    have inj (u v : I K) : bar u = bar v ↔ u = v :=
      ⟨fun hh => by simpa using congrArg bar hh,fun hh => by rw [hh]⟩
    have r (v) (k) : (A *ᵥ v) (bar k) = sign (bar k) * (k.1 - i.1) * v k +
        ((if k = i then c * v (bar j) else 0) - (if k = j then c * v (bar i) else 0)) := by
      simp only [row,twice,inj]; rfl
    have hx : A *ᵥ x = 0 := by
      funext l
      rw [← twice l,r]
      by_cases hh : bar l = i
      · rw [hh]; simp [x,Ne.symm hi]
      simp [x,hh]
    have hy : A *ᵥ y = 0 := by
      suffices h : ∀ k, (A *ᵥ y) (bar k) = 0 from funext fun l => by simpa using h (bar l)
      intro k
      rw [r]
      by_cases hh : k = j
      · subst k
        simp [y,ji,hj',Ne.symm hj',c,f]
      by_cases hh' : k = bar i
      · subst k; simp [y,hh,show (bar i).1 = i.1 from rfl]
      simp [y,hh,hh',Ne.symm hs]
    have H := planeTest ha hE x y hx hy (by
      intro v hv
      refine ⟨v i,v (bar i),?_⟩
      funext k
      by_cases hk : k = i
      · subst k; simp [x,y,Ne.symm (other i),Ne.symm ji]
      by_cases hk' : k = bar i
      · subst k; simp [x,y,Ne.symm hj']
      have hk0 : k.1 ≠ i.1 := by
        intro he
        have hn : k.2 ≠ i.2 := fun eq => hk (Prod.ext he eq)
        apply hk'
        exact Prod.ext he (show k.2 = !i.2 from by revert hn; cases k.2 <;> cases i.2 <;> decide)
      have hv' := congrFun hv (bar k)
      rw [r,Pi.zero_apply,ite_eq_right hk] at hv'
      by_cases hkj : k = j
      · subst k
        rw [ite_eq_left rfl,zero_sub,← sub_eq_add_neg,sub_eq_zero] at hv'
        have hr : v j = t * v (bar i) := mul_left_cancel₀ (mul_ne_zero (nonzero (bar j))
          (sub_ne_zero.mpr hij)) (hv'.trans (mul_assoc _ _ _))
        simp [x,y,hk,hk',hr,mul_comm]
      rw [ite_eq_right hkj,sub_zero,add_zero] at hv'
      have hz := (mul_eq_zero.mp hv').resolve_left (mul_ne_zero (nonzero _) (sub_ne_zero.mpr hk0))
      simp [x,y,hk,hk',hkj,hz]) (obstruction hn hU he hf)
    simpa [x,y,mulVec_add,mulVec_single_one,mulVec_single,Matrix.col_apply,mul_comm] using H
  apply hne
  apply Matrix.ext
  intro i j
  obtain ⟨a,ha⟩ := exists_ne i.1
  have hdiag : E i (bar i) = 0 := by simpa using test i (a,false) ha 0
  by_cases hij : j.1 = i.1
  · by_cases eq : j = i
    · subst j; exact hE.2 i
    have h' : j.2 ≠ i.2 := fun e => eq (Prod.ext hij e)
    have heq : j = bar i := Prod.ext hij (show j.2 = !i.2 from by revert h'; cases j.2 <;> cases i.2 <;> decide)
    rw [heq]
    exact hdiag
  have hh := test i j hij 1
  rw [hdiag,one_mul,zero_add] at hh
  exact hh

end Planes
end Char2Symplectic.Curve
