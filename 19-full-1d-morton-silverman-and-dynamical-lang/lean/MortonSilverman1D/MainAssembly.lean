import MortonSilverman1D.MarkovSelectionClosure
import MortonSilverman1D.HigherDimAndQuadratic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open Finset
open scoped Classical
noncomputable section

/-- The field is generated after choosing the finite set, before sampling. -/
structure Sample (ι α : Type) (m : ℕ) where
  idx : ι
  T : Finset α
  anchor : Fin 3 ↪ T
  x : Fin m → T
  distinct : Function.Injective (Sum.elim (anchor : Fin 3 → T) x)

variable {ι α K : Type}

def anchors {T : Finset α} (a : Fin 3 ↪ T) : Fin 3 ↪ α :=
  ⟨fun j => a j, Subtype.val_injective.comp a.injective⟩

def Sample.point {m : ℕ} (s : Sample ι α m) (j : Fin 3 ⊕ Fin m) : α :=
  (Sum.elim (s.anchor : Fin 3 → s.T) s.x j).val

/-- A common coding of points for the family. Places of each generated field
are numbered independently. Only finite supports are summed. -/
structure LineFamily (ι α K : Type) where
  deg : ι → ℕ
  degree : ι → ℕ
  H : ι → ℝ
  f : ι → α → α
  h : ι → α → ℝ
  hat : ι → α → ℝ
  disc : ι → Finset α → ℝ
  frame : ι → (Fin 3 ↪ α) → α → ℝ
  coord : ι → (Fin 3 ↪ α) → α → K
  badPlaces : ι → Finset α → Finset ℕ
  weight : ι → Finset α → ℕ → ℝ
  contact : ∀ m, Sample ι α m → Finset ℕ
  basisVal : ι → Finset α → ℕ → ℕ → ℤ
  defect : ι → Finset α → ℕ → Finset α → ℕ → ℝ
  localCost : ι → Finset α → ℕ → α → α → ℝ
  e : ι → Finset α → α → α → ℝ

namespace LineFamily
variable (F : LineFamily ι α K)

def bad (i : ι) (T : Finset α) := ∑ w ∈ F.badPlaces i T, F.weight i T w

def unionCount (m : ℕ) (s : Sample ι α m) :=
  ∑ w ∈ F.contact m s, F.weight s.idx s.T w

def productInput [Field K] [CharZero K] : Prop :=
  VojtaProductInput (β := Sample ι α) (fun _ s => F.degree s.idx)
    (fun _ s j => F.coord s.idx (anchors s.anchor) (s.x j))
    (fun _ s j => F.frame s.idx (anchors s.anchor) (s.x j))
    (fun _ s => F.disc s.idx s.T) F.unionCount

def resultantR (d : ℕ) := 2 * (d : ℝ) + Real.log (Nat.factorial (2*d))
def resultantA (d : ℕ) := resultantR d / ((d : ℝ) - 1)

/-- Structural laws for the chosen arithmetic realization. The last law is
the local cross-ratio test of (12), restricted to good places. -/
structure Laws : Prop where
  height : ∀ i, 1 ≤ F.H i
  scale : ∀ i x, F.hat i (F.f i x) = F.deg i * F.hat i x
  fiber : ∀ i (S : Finset α) y, (S.filter fun x => F.f i x = y).card ≤ F.deg i
  zero : ∀ i a j, F.frame i a (a j) = 0
  inj : ∀ i a, Set.InjOn (F.coord i a) {x | 0 < F.frame i a x}
  nonneg : ∀ i T x y, 0 ≤ F.e i T x y
  diag : ∀ i T x, F.e i T x x = 0
  symm : ∀ i T x y, F.e i T x y = F.e i T y x
  weights : ∀ i T w, 0 ≤ F.weight i T w
  localNonneg : ∀ i T w x y, 0 ≤ F.localCost i T w x y
  localSum : ∀ i T (W : Finset ℕ) x y, x ∈ T → y ∈ T →
    ∑ w ∈ W, F.localCost i T w x y ≤ F.e i T x y
  reduction : ∀ m (s : Sample ι α m) w, w ∈ F.contact m s → w ∉ F.badPlaces s.idx s.T →
    ∃ j k, j ≠ k ∧ F.weight s.idx s.T w ≤ F.localCost s.idx s.T w (s.point j) (s.point k) ∧
      F.weight s.idx s.T w ≤ F.localCost s.idx s.T w (s.point k) (s.point j)

private theorem count_union (L : F.Laws) (m : ℕ) (s : Sample ι α m) :
    F.unionCount m s ≤ F.bad s.idx s.T +
      (∑ j, ∑ k, F.e s.idx s.T (s.point j) (s.point k)) / 2 := by
  let W := F.contact m s \ F.badPlaces s.idx s.T
  let c := fun w j k => F.localCost s.idx s.T w (s.point j) (s.point k)
  have hn (w j k) : 0 ≤ c w j k := L.localNonneg _ _ _ _ _
  have hsingle (w) (hw : w ∈ W) :
      2 * F.weight s.idx s.T w ≤ ∑ j, ∑ k, c w j k := by
    obtain ⟨hp,hb⟩ := mem_sdiff.mp hw
    obtain ⟨j,k,hjk,h₁,h₂⟩ := L.reduction m s w hp hb
    have sub : ({j,k} : Finset _) ⊆ univ := subset_univ _
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
      (fun i _ _ => sum_nonneg fun r _ => hn w i r))
    rw [sum_pair hjk, two_mul]
    exact add_le_add (h₁.trans (single_le_sum (fun r _ => hn w j r) (mem_univ k)))
      (h₂.trans (single_le_sum (fun r _ => hn w k r) (mem_univ j)))
  have hgood : (∑ w ∈ W, F.weight s.idx s.T w) ≤
      (∑ j, ∑ k, F.e s.idx s.T (s.point j) (s.point k)) / 2 := by
    rw [le_div_iff₀ (by norm_num), mul_comm, mul_sum]
    refine (sum_le_sum hsingle).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun j _ => ?_
    rw [sum_comm]
    exact sum_le_sum fun k _ => L.localSum _ _ _ _ _ (Subtype.property _) (Subtype.property _)
  unfold unionCount bad
  rw [← sum_inter_add_sum_sdiff (F.contact m s) (F.badPlaces s.idx s.T)]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun w _ _ => L.weights _ _ w)) hgood

theorem pairAvg_subtype (T : Finset α) (e : α → α → ℝ) :
    pairAvg univ (fun x y : T => e x y) = pairAvg T e := by
  simp only [pairAvg, univ_eq_attach, card_attach, sum_attach]
  rw [sum_attach T (fun x => ∑ y ∈ T, e x y)]

def Baker : Prop := ∀ i T, 2 ≤ F.deg i →
  BakerIterationDeterminantInput (F.deg i) (resultantA (F.deg i)) (F.H i)
    (F.hat i) T (F.e i T) (fun w => w ∉ F.badPlaces i T) (F.basisVal i T) (F.defect i T)

def Minor : Prop := ∀ i a, 2 ≤ F.deg i →
  MinorHeightInterpolationInput (F.deg i) (F.H i) (F.f i) (F.frame i a)

def Small (d D : ℕ) (a : ℝ) (B : ℕ) : Prop :=
  ∀ i, F.deg i = d → F.degree i ≤ D → ∀ S : Finset α,
    (∀ x ∈ S, F.hat i x ≤ a * F.H i) → S.card ≤ B

private theorem enlarged (L : F.Laws) {i : ι} {a : ℝ} (ha : 0 < a)
    (hd : 2 ≤ F.deg i) {S : Finset α} (hs : ∀ x ∈ S, F.hat i x ≤ a * F.H i) :
    ∀ x ∈ S ∪ S.image (F.f i), F.hat i x ≤ F.deg i * a * F.H i := by
  have hp : 0 < F.H i := lt_of_lt_of_le zero_lt_one (L.height i)
  intro x hx
  rw [mul_assoc]
  rcases mem_union.mp hx with h|h
  · exact (hs x h).trans (le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast show 1 ≤ F.deg i by omega))
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  rw [L.scale]
  exact mul_le_mul_of_nonneg_left (hs y hy) (by positivity)

variable [Field K]

private theorem select_sample (L : F.Laws) (minor : F.Minor)
    {i : ι} {S : Finset α} {m : ℕ} (hd : 2 ≤ F.deg i)
    (P : MvPolynomial (Fin m) K) (hp : P ≠ 0)
    (hH : poolThreshold (F.deg i) < F.H i) (hs : 4 * F.deg i ≤ S.card)
    (hr : m+3 ≤ S.card)
    (hg : ((2*(P.totalDegree + m.choose 2)+1 : ℕ) : ℝ) ≤ poolRho (F.deg i) * S.card) :
    let T := S ∪ S.image (F.f i)
    ∃ (a : Fin 3 ↪ T) (x : Fin m → T), Function.Injective (Sum.elim a x) ∧
      (∀ j, poolLambda (F.deg i) * F.H i ≤ F.frame i (anchors a) (x j)) ∧
      MvPolynomial.eval (fun j => F.coord i (anchors a) (x j)) P ≠ 0 ∧
      markCost (fun u v : T => F.e i T u v) (Sum.elim a x) ≤
        markJ (F.deg i) m * pairAvg T (F.e i T) := by
  intro T
  have hT : S.card ≤ Fintype.card T := by
    rw [Fintype.card_coe]
    exact card_le_card subset_union_left
  have ρ : 0 < poolRho (F.deg i) := by unfold poolRho; positivity
  have τ : 0 < poolLambda (F.deg i) * F.H i :=
    mul_pos (by unfold poolLambda; positivity) (lt_of_lt_of_le zero_lt_one (L.height i))
  have big := hg.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hT) ρ.le)
  rw [← pairAvg_subtype]
  exact lemma6_markov_selection P hp (fun u v : T => F.e i T u v)
    (fun _ _ => L.nonneg _ _ _ _) (fun _ => L.diag _ _ _)
    _ _ ρ τ (hr.trans hT) big (fun a x => F.frame i (anchors a) x)
    (fun a x => F.coord i (anchors a) x) (fun a j => L.zero i (anchors a) j)
    (fun a _ hu _ hv he => Subtype.ext (L.inj i (anchors a) (τ.trans_le hu) (τ.trans_le hv) he))
    (fun a => high_pool_subtype (minor i (anchors a) hd) hH hs (L.fiber i S))

end LineFamily

open LineFamily

variable (F : LineFamily ι α K)
section Arithmetic
variable [Field K] [CharZero K]

set_option maxHeartbeats 1600000 in
theorem theorem1_small_points_bound (L : F.Laws) (v : F.productInput)
    (syl : SylvesterBadPrimeAndHeightInput F.deg F.H F.bad F.h F.hat)
    (field : NonGrowingFieldDiscriminantInput F.degree F.H F.h F.disc)
    (baker : F.Baker) (minor : F.Minor) (d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D) :
    ∃ (a : ℝ) (B : ℕ), 0 < a ∧ 1 ≤ B ∧ F.Small d D a B := by
  let A := resultantA d
  let R := resultantR d
  obtain ⟨hA, _, sy⟩ := syl d hd
  change 0 < A at hA
  let b := A + d + 1
  have hb : 1 ≤ b := le_add_of_nonneg_left (by positivity)
  let E := D * (b + 2 * Real.log (D + 1)) + Real.log (D + 1)
  let C := ((D : ℝ) - 1) * (Real.log 2 + 2 * (D + 1) * E)
  obtain ⟨_, discr, north⟩ := field D hD b hb
  obtain ⟨m,hm,_,pick⟩ := section4_parameter_choice_and_height_bound d hd A (C+R)
  obtain ⟨Cm,_,G,hG,hv⟩ := v m D hm hD
  obtain ⟨P,hP,transfer⟩ := rational_grid_eval (K := K) G hG
  obtain ⟨k,a,l,hk,hq,ha,ha',hl,hkl,hr,hg,close⟩ := pick Cm P.totalDegree
  let H₀ := max 1 (max (poolThreshold d) (4*Cm / (m * poolLambda d)))
  let U := ⌈(2 : ℝ)^D * Real.exp (D * b * H₀)⌉₊ + 1
  let N := 1 + D * (2*U + 1)^(D+1)
  have hn := north H₀ (le_max_left _ _)
  refine ⟨a,max 1 (max l N),ha,le_max_left _ _,?_⟩
  intro i hi hdeg S hS
  have hH := L.height i
  have hpos := zero_lt_one.trans_le hH
  have hd' : 2 ≤ F.deg i := hi.symm ▸ hd
  let T := S ∪ S.image (F.f i)
  have hs : ∀ x ∈ T, F.hat i x ≤ d * a * F.H i := by
    rw [← hi]
    exact enlarged F L ha hd' hS
  obtain ⟨height,bad⟩ := sy i hi
  have weil (x) (hx : x ∈ T) : F.h i x ≤ b * F.H i := by
    have hw : F.h i x - F.hat i x ≤ A * F.H i := (abs_le.mp (height x)).2
    have hda := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg d : (0:ℝ) ≤ d)) hpos.le
    unfold b
    linarith only [hw,hda,hs x hx,hpos]
  apply le_trans _ (le_max_right _ _)
  by_cases hlow : F.H i ≤ H₀
  · exact (hn i hdeg S fun x hx => (weil x (mem_union_left _ hx)).trans
      (mul_le_mul_of_nonneg_left hlow (by linarith only [hb]))).trans (le_max_right _ _)
  by_cases short : S.card ≤ l
  · exact short.trans (le_max_left _ _)
  have hls := le_of_not_ge short
  have hlarge := (max_lt_iff.mp (max_lt_iff.mp (lt_of_not_ge hlow)).2)
  have hρ : 0 < poolRho d := by unfold poolRho; positivity
  have big := hg.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hls) hρ.le)
  have sel := select_sample F L minor (S := S) hd' P hP
    (by rw [hi]; exact hlarge.1) (by rw [hi]; exact hl.trans hls) (hr.trans hls)
    (by rw [hi]; exact big)
  rw [hi] at sel
  obtain ⟨u,x,hux,hhigh,hoff,hcost⟩ := sel
  let s : Sample ι α m := ⟨i,T,u,x,hux⟩
  have det := baker i T hd'
  rw [hi] at det
  have avg := lemma4_pair_collision_average det (L.diag i T) hk hq
    (hkl.trans (hls.trans (card_le_card subset_union_left))) (by positivity : 0 ≤ (d:ℝ)*a) hH hs
  have upper := hcost.trans (mul_le_mul_of_nonneg_left avg (markJ_pos d m).le)
  have vo := hv s hdeg (transfer _ hoff)
  have lower : (m:ℝ) * (poolLambda d * F.H i) ≤ ∑ j, F.frame i (anchors u) (x j) := by
    simpa using sum_le_sum (s := univ) (fun j _ => hhigh j)
  have bound := close (F.H i) _ hH upper
  apply False.elim
  apply hlarge.2.not_ge
  apply bound
  refine (mul_le_mul_of_nonneg_left lower (by norm_num : (0:ℝ) ≤ 1/2)).trans (vo.trans ?_)
  have hc := count_union F L m s
  have hdsc : F.disc i T ≤ C * F.H i := discr i hdeg T weil
  have hbT : F.bad i T ≤ R * F.H i := bad T
  rw [add_mul, add_assoc (C * F.H i)]
  exact add_le_add_left (add_le_add hdsc (hc.trans (add_le_add hbT le_rfl))) _

/-- The same pair of constants works throughout each degree stratum. -/
def LineBound (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ d D, 2 ≤ d → 1 ≤ D → ∀ i, F.deg i = d → F.degree i ≤ D →
    ∃ U : Finset α, U.card ≤ B d D ∧ ∀ x,
      (¬Function.Injective fun j : ℕ => (F.f i)^[j] x) → x ∈ U

section Assembly
variable (L : F.Laws) (v : F.productInput)
    (syl : SylvesterBadPrimeAndHeightInput F.deg F.H F.bad F.h F.hat)
    (field : NonGrowingFieldDiscriminantInput F.degree F.H F.h F.disc)
    (baker : F.Baker) (minor : F.Minor)

include L v syl field baker minor

theorem theorem1_morton_silverman_preper : ∃ B, LineBound F B := by
  choose a B h using fun d D =>
    theorem1_small_points_bound F L v syl field baker minor (max 2 d) (max 1 D)
      (le_max_left _ _) (le_max_left _ _)
  refine ⟨B, ?_⟩
  intro d D hd hD i hi hdeg
  obtain ⟨ha,_,small⟩ := h d D
  rw [max_eq_right hd, max_eq_right hD] at small
  exact preper_from_small hd ha (L.height i) (by rw [← hi]; exact L.scale i)
    (small i hi hdeg)

theorem theorem1_dynamical_lang_gap (d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D) :
    ∃ (a : ℝ) (B : ℕ), 0 < a ∧ 1 ≤ B ∧ F.Small d D a B ∧
      ∀ i, F.deg i = d → F.degree i ≤ D → ∀ x,
        Function.Injective (fun j : ℕ => (F.f i)^[j] x) →
          a / (d : ℝ)^B * F.H i < F.hat i x := by
  obtain ⟨a,B,ha,hB,h⟩ := theorem1_small_points_bound F L v syl field baker minor d D hd hD
  exact ⟨a,B,ha,hB,h,fun i hi hdeg => gap_from_small hd ha (L.height i)
    (by rw [← hi]; exact L.scale i) (h i hi hdeg)⟩

theorem theorem11_quadratic_period_finiteness {β : Type} {D : ℕ} (hD : 1 ≤ D)
    (portrait : ℕ → ℕ → Set β) (disc hc : β → ℝ) (slope : ℕ → ℕ → ℝ)
    (arith : QuadraticHalfHeightAndDynatomicInput D portrait disc hc bmSigma slope)
    (realize : ∀ m n, 1 ≤ n → ∀ y ∈ portrait m n, ∃ (i : ι) (S : Finset α),
      F.deg i = 2 ∧ F.degree i ≤ D ∧ S.card = m+n ∧
      ∀ x ∈ S, ¬Function.Injective fun j : ℕ => (F.f i)^[j] x) :
    {x | ∃ m n, 1 ≤ n ∧ QuadraticRange D m n ∧ x ∈ portrait m n}.Finite := by
  obtain ⟨B,h⟩ := theorem1_morton_silverman_preper F L v syl field baker minor
  apply quadratic_from_preper hD arith (fun i : {i // F.deg i = 2 ∧ F.degree i ≤ D} => F.f i)
    (B := B 2 D) (fun i => h 2 D le_rfl hD i i.property.1 i.property.2)
  intro m n hn y hy
  obtain ⟨i,S,hi,hdeg,hs,hx⟩ := realize m n hn y hy
  exact ⟨⟨i,hi,hdeg⟩,S,hs,hx⟩

end Assembly
end Arithmetic

/-- A set of geometric points realized in one field, with its coordinate
identification injective on that set. -/
def OnLine {β : Type} (d D : ℕ) (Z : Set β) : Prop :=
  ∃ (i : ι) (c : β → α), F.deg i = d ∧ F.degree i ≤ D ∧ Set.InjOn c Z ∧
    ∀ x ∈ Z, ¬Function.Injective fun j : ℕ => (F.f i)^[j] (c x)

section Geometry
variable {F} {B : ℕ → ℕ → ℕ} {β : Type} {d D : ℕ}

private theorem line_cover (bound : LineBound F B) (hd : 2 ≤ d) (hD : 1 ≤ D)
    {Z : Set β} (hz : OnLine F d D Z) :
    ∃ U : Finset β, U.card ≤ B d D ∧ ∀ x ∈ Z, x ∈ U := by
  obtain ⟨i,c,hi,he,hin,hx⟩ := hz
  obtain ⟨V,hv,hmem⟩ := bound d D hd hD i hi he
  have sub : c '' Z ⊆ (V : Set α) := by
    rintro _ ⟨x,h,rfl⟩
    exact hmem _ (hx x h)
  have fin := (V.finite_toSet.subset sub).of_finite_image hin
  refine ⟨fin.toFinset, ?_, fun _ h => fin.mem_toFinset.mpr h⟩
  apply le_trans _ hv
  exact card_le_card_of_injOn c (fun x h => hmem _ (hx x (fin.mem_toFinset.mp h)))
    (by simpa using hin)

variable (F) [Field K] [CharZero K]
variable (L : F.Laws) (v : F.productInput)
    (syl : SylvesterBadPrimeAndHeightInput F.deg F.H F.bad F.h F.hat)
    (field : NonGrowingFieldDiscriminantInput F.degree F.H F.h F.disc)
    (baker : F.Baker) (minor : F.Minor)
include L v syl field baker minor

theorem theorem8_flag_tower_preper [DecidableEq β] (hd : 2 ≤ d) (hD : 1 ≤ D) :
    ∃ B, LineBound F B ∧ ∀ (N : ℕ) (T : ℕ → Finset β), OnLine F d D (T 0 : Set β) →
      (∀ k < N, ∃ (c : β) (π : β → β),
        (∀ x ∈ (T (k+1)).erase c, π x ∈ T k) ∧
        ∀ y ∈ T k, ∃ (i j : ℕ) (t : β → β) (U : Finset β),
          i ≤ (T k).card ∧ 1 ≤ j ∧ j ≤ (T k).card ∧ OnLine F (d^j) D (U : Set β) ∧
          let W := ((T (k+1)).erase c).filter fun x => π x = y
          (∀ x ∈ W, t x ∈ U) ∧ ∀ z ∈ U, (W.filter fun x => t x = z).card ≤ d^i) →
      (T N).card ≤ towerBound B d D N := by
  obtain ⟨B,h⟩ := theorem1_morton_silverman_preper F L v syl field baker minor
  refine ⟨B,h,?_⟩
  intro N T hbase steps
  apply theorem8_projection_tower_bound T hd
  · obtain ⟨V,hv,hs⟩ := line_cover h hd hD hbase
    exact (card_le_card (show T 0 ⊆ V from fun x hx => hs x hx)).trans hv
  intro k hk
  obtain ⟨c,π,hπ,hf⟩ := steps k hk
  refine ⟨c,π,hπ,?_⟩
  intro y hy
  obtain ⟨i,j,t,U,hi,hj,hj',hu,ht⟩ := hf y hy
  obtain ⟨V,hv,hs⟩ := line_cover h (hd.trans (Nat.le_self_pow (by omega : j ≠ 0) d)) hD hu
  exact ⟨i,j,t,U,hi,hj,hj',(card_le_card (show U ⊆ V from fun x hx => hs x hx)).trans hv,ht⟩

theorem corollary9_finite_factor_preper {γ : Type} [DecidableEq β] {s a b : ℕ}
    (hD : 1 ≤ a*b*D) (deg : Fin s → ℕ) (hd : ∀ i, 2 ≤ deg i) :
    ∃ B, LineBound F B ∧ ∀ (T : Finset γ) (lift : γ → Fin s → β) (g : Fin s → β → β),
      Set.InjOn lift ↑T →
      (∀ x ∈ T, ∀ i, OnLine F (deg i) (a*b*D) (Set.range fun j : ℕ => (g i)^[j] (lift x i))) →
      (∀ (i : Fin s) (u v : ℕ), u < v → ∃ U : Finset β,
        U.card ≤ deg i ^ u + deg i ^ v ∧ ∀ z, (g i)^[u] z = (g i)^[v] z → z ∈ U) →
      ((∀ i, OnLine F (deg i) (a*b*D) ((fun x => lift x i) '' (T : Set γ))) →
        T.card ≤ ∏ i, B (deg i) (a*b*D)) ∧
      T.card ≤ ∏ i, tailBound (deg i) (B (deg i) (a*b*D)) := by
  obtain ⟨B,h⟩ := theorem1_morton_silverman_preper F L v syl field baker minor
  refine ⟨B,h,?_⟩
  intro T lift g hin orbit roots
  have bounds := corollary9_finite_factor_bound (B := B) (a := a) (b := b) (D := D)
    T lift deg g hin (by
      intro x hx i
      obtain ⟨U,hu,hs⟩ := line_cover h (hd i) hD (orbit x hx i)
      exact ⟨U,hu,fun j => hs _ ⟨j,rfl⟩⟩) roots
  refine ⟨fun common => bounds.1 ?_,bounds.2⟩
  intro i
  obtain ⟨U,hu,hs⟩ := line_cover h (hd i) hD (common i)
  exact ⟨U,hu,fun x hx => hs _ ⟨x,hx,rfl⟩⟩

end Geometry
end
