import GraphMatroidZenithCore.LatinFixed

/-! Fixed ordinary rows of the saturated colors. -/

namespace GraphMatroidZenith
open Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def LatinDistinct (D : LatinBoard ι) (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, (∀ k, D (i,k) = D (j,k)) → i = j

theorem latinDet_distinct {D : LatinBoard ι} {s : Finset ι}
    (hn : (latinMatrix ℤ D).det ≠ 0) : LatinDistinct D s := by
  intro i _ j _ h
  by_contra hij
  apply hn
  apply Matrix.det_zero_of_row_eq hij
  funext k
  simp [latinMatrix,h]

theorem latinPower_distinct {D : LatinBoard ι} {s : Finset ι} {k : ℕ}
    (ho : Odd k) (hn : latinPower ℤ k D ≠ 0) : LatinDistinct D s := by
  intro i _ j _ h
  by_contra hij
  have hs : latinRename (Equiv.swap i j) (Equiv.refl ι) D = D := by
    ext ⟨u,v⟩
    rw [latinRename_apply]
    change D (Equiv.swap i j u,v) = D (u,v)
    rw [Equiv.swap_apply_def]
    split_ifs <;> subst_vars <;> simp [h]
  have hh := latinPower_rename (Equiv.swap i j) (Equiv.refl ι) D k
  rw [hs,Equiv.Perm.sign_swap hij,Equiv.Perm.sign_refl] at hh
  simp only [Units.val_neg, Units.val_one, mul_one, ho.neg_one_pow, neg_one_mul] at hh
  omega

theorem latinMinor_distinct {D : LatinBoard ι} {s : Finset ι} {a b : ι}
    (hn : (latinMatrix ℤ D).adjugate b a ≠ 0) (ha : a ∉ s) : LatinDistinct D s := by
  intro i hi j hj h
  by_contra hij
  apply hn
  rw [Matrix.adjugate_apply]
  apply Matrix.det_zero_of_row_eq hij
  funext k
  simp [updateRow_apply,latinMatrix,h,ne_of_mem_of_not_mem hi ha,ne_of_mem_of_not_mem hj ha]

noncomputable def latinFlip (D : LatinBoard ι) : LatinBoard ι :=
  Finsupp.equivMapDomain (Equiv.prodComm _ _) D

omit [DecidableEq ι] [Fintype ι] in
theorem latinFlip_apply (D : LatinBoard ι) (i j : ι) : latinFlip D (i,j) = D (j,i) := rfl

theorem latinFlip_power (D : LatinBoard ι) (k : ℕ) :
    latinPower ℤ k (latinFlip D) = latinPower ℤ k D := by
  let e := Equiv.prodComm ι ι
  have hm : (MvPolynomial.rename (R := ℤ) e).mapMatrix (latinX ι ℤ) =
      (latinX ι ℤ).transpose := by
    ext i j : 1
    exact MvPolynomial.rename_X _ _
  unfold latinPower latinFlip
  rw [← MvPolynomial.coeff_rename_mapDomain e e.injective _ D, map_pow,AlgHom.map_det,hm,
    Matrix.det_transpose,Finsupp.equivMapDomain_eq_mapDomain]

theorem latinFlip_minor (D : LatinBoard ι) (a b : ι) :
    (latinMatrix ℤ (latinFlip D)).adjugate a b = (latinMatrix ℤ D).adjugate b a := by
  change (latinMatrix ℤ D).transpose.adjugate a b = _
  rw [← Matrix.adjugate_transpose]
  rfl

def LatinLively (p : ℕ) (D : LatinBoard ι) : Prop :=
  LatinRegular p D ∧ (latinPower ℤ p D ≠ 0 ∨ (latinMatrix ℤ D).det ≠ 0)

theorem LatinLively.distinct {p : ℕ} {D : LatinBoard ι} (h : LatinLively p D)
    (ho : Odd p) {s : Finset ι} : LatinDistinct D s :=
  h.2.elim (latinPower_distinct ho) latinDet_distinct

theorem LatinLively.flip {p : ℕ} {D : LatinBoard ι} (h : LatinLively p D) :
    LatinLively p (latinFlip D) := by
  refine ⟨⟨fun _ => h.1.simple _,h.1.col,h.1.row⟩,?_⟩
  rw [latinFlip_power]
  change latinPower ℤ p D ≠ 0 ∨ (latinMatrix ℤ D).transpose.det ≠ 0
  rw [Matrix.det_transpose]
  exact h.2

variable {p k m r : ℕ} [Fact p.Prime]
local notation "I" => LatinIndex p k m

theorem latinBlock_budget {g : LongRot p k} {s : Finset I} {b : Fin k}
    (hb : g.2 b ≠ 0) (hs : ∀ i ∈ s, latinMove m g.1 i = i) {D : LatinBoard I}
    (h : LatinFixed g D) (hr : ∀ i ∈ s, latinDeg D i = p) (hd : LatinDistinct D s)
    (he : ∀ e, D e ≤ 1) : (∑ i ∈ s, D (i,Sum.inl (b,0))) ≤ 1 := by
  by_cases hn : ∀ i ∈ s, D (i,Sum.inl (b,0)) = 0
  · rw [sum_eq_zero hn]
    omega
  push Not at hn
  obtain ⟨i,hi,hu⟩ := hn
  rw [sum_eq_single_of_mem i hi]
  · exact he _
  · intro j hj hj'
    by_contra hv
    apply hj'
    apply hd _ hj _ hi
    intro l
    exact (latinBlock_saturate h (hs j hj) hb hv (hr j hj) l).trans
      (latinBlock_saturate h (hs i hi) hb hu (hr i hi) l).symm

theorem latinCollision (hp : 5 ≤ p) (hm : m < p) (hm' : 0 < m)
    {A B C : LatinBoard I} {D : Fin r → LatinBoard I} {g : LongRot p k}
    (h : ∀ e, A e + B e + (C e + ∑ i, D i e) = 1)
    (ha : LatinFixed g A) (hb : LatinFixed g B) (hc : LatinFixed g C)
    (hd : ∀ i, LatinFixed g (D i)) (hn : ∀ i, LatinLively p (D i))
    (hr : LatinRegular m C) (hg : g ≠ 0) {s : Finset I}
    (hs : ∀ i ∈ s, latinMove m g.1 i = i)
    (hA : ∀ i ∈ s, latinDeg A i = p) (hB : ∀ i ∈ s, latinDeg B i = p)
    (hda : LatinDistinct A s) (hdb : LatinDistinct B s) : #s ≤ r + 2 := by
  obtain ⟨b,hb'⟩ := (latinActive hc hr hm hm' hg).2
  let z : I := Sum.inl (b,0)
  have h₁ := latinBlock_budget hb' hs ha hA hda (fun e => by specialize h e; omega)
  have h₂ := latinBlock_budget hb' hs hb hB hdb (fun e => by specialize h e; omega)
  have h₃ (j : Fin r) : ∑ i ∈ s, D j (i,z) ≤ 1 := by
    exact latinBlock_budget hb' hs (hd j) (fun i _ => (hn j).1.row i)
      ((hn j).distinct ((Fact.out : p.Prime).odd_of_ne_two (by omega))) (hn j).1.simple
  have h₄ : ∑ i ∈ s, C (i,z) = 0 :=
    sum_eq_zero fun i hi => latinShort hc hr hm (hs i hi) hb' 0
  have he : ∑ i ∈ s, (A (i,z) + B (i,z) + (C (i,z) + ∑ j, D j (i,z))) = #s := by
    simp [h]
  have ht := sum_le_sum (s := univ) (fun j _ => h₃ j)
  rw [sum_comm] at ht
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at ht
  simp only [sum_add_distrib,h₄] at he
  change ∑ i ∈ s, A (i,z) ≤ 1 at h₁
  change ∑ i ∈ s, B (i,z) ≤ 1 at h₂
  omega

end GraphMatroidZenith
