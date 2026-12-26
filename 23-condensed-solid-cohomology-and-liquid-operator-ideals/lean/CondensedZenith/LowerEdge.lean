import CondensedZenith.LowerFaces

/-! A new vertex introduced by a halfspace lies on an old edge.
No assumption about simple vertices or independent incident rows is used. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open Finset
open scoped Classical

def linked (P : Finset Plane) (x y : Vec) :=
  3 ≤ (tight P x ∩ tight P y).card ∧
  ∀ w, vertex P w → tight P x ∩ tight P y ⊆ tight P w → w=x ∨ w=y

def crossingPoint (p : Plane) (x y : Vec) : Vec :=
  fun i => (slack p x * y i - slack p y * x i) / (slack p x - slack p y)

variable {P : Finset Plane} {p : Plane} {x y z d u : Vec}

lemma fromFace (h : tight P z ⊆ tight P x) : nullDir P z (x-z) := by
  intro f hf
  rw [pairingDiff,(mem_filter.mp (h hf)).2.symm,(mem_filter.mp hf).2,sub_self]

lemma oneDirection (h : isolated (insert p P) z) (hd : nullDir P z d)
    (hp : pairing p.coeff d ≠ 0) (hu : nullDir P z u) :
    u = (pairing p.coeff u / pairing p.coeff d) • d := by
  apply sub_eq_zero.mp
  apply isolation h
  · intro f hf
    rw [pairingDiff,pairingScale,hu f hf,hd f hf,mul_zero,sub_self]
  intro _
  rw [pairingDiff,pairingScale,div_mul_cancel₀ _ hp,sub_self]

lemma endpoint (h : vertex (insert p P) z) (hd : nullDir P z d)
    (hp : pairing p.coeff d ≠ 0) {a : ℝ}
    (hv : feasible P (linePoint z d a))
    (hs : tight P z ⊂ tight P (linePoint z d a)) : vertex P (linePoint z d a) := by
  refine ⟨hv,?_⟩
  intro v hu
  have he := oneDirection (u := v) h.2 hd hp (fun f hf => hu f (hs.1 hf))
  obtain ⟨g,hg,hn⟩ := Finset.not_subset.mp hs.2
  have hg' : pairing g.coeff d ≠ 0 := by
    intro hg'
    apply hn
    obtain ⟨hp',ht⟩ := mem_filter.mp hg
    rw [onLine,hg',mul_zero,add_zero] at ht
    exact mem_filter.mpr ⟨hp',ht⟩
  have eq := hu g hg
  rw [he,pairingScale] at eq
  exact he.trans (by rw [(mul_eq_zero.mp eq).resolve_right hg',zero_smul])

lemma vertexPast (hz : feasible P z) (hd : d ≠ 0) {a b : ℝ} (ha : 0 < a)
    (hx : vertex P (linePoint z d a)) (hy : feasible P (linePoint z d b)) :
    b ≤ a := by
  by_contra! h
  apply hd
  apply hx.2
  intro f hf
  obtain ⟨hp,he⟩ := mem_filter.mp hf
  have hb := hy f hp
  rw [onLine] at he hb
  have h₁ : pairing f.coeff d ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ ha
    linarith only [he,hz f hp]
  have h₂ : 0 ≤ pairing f.coeff d := by
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr h)
    linarith only [he,hb]
  exact le_antisymm h₁ h₂

lemma sameSide (hz : feasible P z) (hd : d ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : vertex P (linePoint z d a)) (hy : vertex P (linePoint z d b)) :
    linePoint z d a = linePoint z d b := by
  rw [le_antisymm (vertexPast hz hd hb hy hx.1) (vertexPast hz hd ha hx hy.1)]

lemma reversed (z d : Vec) (b : ℝ) :
    linePoint z (-d) (-b) = linePoint z d b := by
  funext i
  simp [linePoint]

lemma joined (h : vertex (insert p P) z) (hd : nullDir P z d)
    (hp : pairing p.coeff d ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : vertex P (linePoint z d a)) (hy : vertex P (linePoint z (-d) b))
    (hs : tight P z ⊆ tight P (linePoint z d a)) (ht : tight P z ⊆ tight P (linePoint z (-d) b)) :
    linked P (linePoint z d a) (linePoint z (-d) b) := by
  have hn : d ≠ 0 := by
    intro he
    exact hp (by simp [he,pairing])
  have sub : tight P z ⊆ tight P (linePoint z d a) ∩ tight P (linePoint z (-d) b) :=
    fun _ hf => mem_inter.mpr ⟨hs hf,ht hf⟩
  have hz := (feasibleInsert.mp h.1).1
  refine ⟨(oldRank h.2).trans (card_le_card sub),?_⟩
  intro w hw hsub
  let t := pairing p.coeff (w-z) / pairing p.coeff d
  have he : w = linePoint z d t := by
    have e := oneDirection h.2 hd hp (fromFace (sub.trans hsub))
    funext i
    exact (sub_eq_iff_eq_add'.mp (congrFun e i))
  have hn' : t ≠ 0 := by
    intro hzero
    have hh : w = z := he.trans (by funext i; simp [hzero,linePoint])
    rw [hh] at hw
    exact hn (hw.2 d hd)
  rcases lt_or_gt_of_ne hn' with ht'|ht'
  · right
    have hq := he.trans (reversed z d t).symm
    rw [hq] at hw ⊢
    exact sameSide hz (neg_ne_zero.mpr hn) (neg_pos.mpr ht') hb hw hy
  left
  rw [he] at hw ⊢
  exact sameSide hz hn ht' ha hw hx

lemma lineSlack (p : Plane) (x d : Vec) (a : ℝ) :
    slack p (linePoint x d a) = slack p x + a*pairing p.coeff d := by
  unfold slack
  rw [onLine]
  ring

lemma segmentPoint (h : slack p z = 0) (hd : 0 < pairing p.coeff d)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < slack p (linePoint z d a) ∧ slack p (linePoint z (-d) b) < 0 ∧
      z = crossingPoint p (linePoint z d a) (linePoint z (-d) b) := by
  have hp : 0 < slack p (linePoint z d a) := by
    rw [lineSlack,h,zero_add]
    exact mul_pos ha hd
  have hq : slack p (linePoint z (-d) b) < 0 := by
    rw [lineSlack,h,zero_add,reversePairing]
    exact mul_neg_of_pos_of_neg hb (neg_lt_zero.mpr hd)
  refine ⟨hp,hq,?_⟩
  funext i
  apply (eq_div_iff (sub_pos.mpr (hq.trans hp)).ne').mpr
  rw [lineSlack,lineSlack,h,reversePairing]
  simp only [linePoint,Pi.neg_apply]
  ring

theorem newVertex (hp : noEscape P) (h : vertex (insert p P) z)
    (hn : ¬ isolated P z) :
    ∃ x y, vertex P x ∧ vertex P y ∧ linked P x y ∧ 0 < slack p x ∧ slack p y < 0 ∧
      z = crossingPoint p x y := by
  have hz := (feasibleInsert.mp h.1).1
  unfold isolated at hn
  push Not at hn
  obtain ⟨v,hv,hne⟩ := hn
  have hzero : slack p z = 0 := by
    by_contra bad
    exact hne (isolation h.2 hv (fun e => (bad e).elim))
  have hh : pairing p.coeff v ≠ 0 := fun e => hne (isolation h.2 hv (fun _ => e))
  obtain ⟨d,hd,hdn,hpd⟩ :
      ∃ u : Vec, nullDir P z u ∧ u ≠ 0 ∧ 0 < pairing p.coeff u := by
    rcases lt_or_gt_of_ne hh with hl|hg
    · exact ⟨-v,memNull hv,neg_ne_zero.mpr hne,by rw [reversePairing]; exact neg_pos.mpr hl⟩
    exact ⟨v,hv,hne,hg⟩
  obtain ⟨a,ha,hs,hsa⟩ := advancing hz hd (hp _ hdn)
  obtain ⟨b,hb,ht,htb⟩ := advancing hz (memNull hd) (hp _ (neg_ne_zero.mpr hdn))
  have hx := endpoint h hd hpd.ne' hs hsa
  have hy := endpoint h (memNull hd) (by rw [reversePairing]; exact neg_ne_zero.mpr hpd.ne') ht htb
  exact ⟨_,_,hx,hy,joined h hd hpd.ne' ha hb hx hy hsa.1 htb.1,segmentPoint hzero hpd ha hb⟩

end CondensedZenith.Anisotropic
