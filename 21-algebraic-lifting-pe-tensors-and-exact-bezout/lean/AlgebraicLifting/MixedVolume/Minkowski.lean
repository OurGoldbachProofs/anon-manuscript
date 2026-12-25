import AlgebraicLifting.MixedVolume.VolumeFinite
import Mathlib

/-! # Minkowski sums and subtracting a vertex -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open scoped Pointwise
open Finset

variable {ι : Type}

theorem embed_add (x y : ι → ℕ) : embed (x + y) = embed x + embed y := by
  ext; simp [embed]

theorem embed_nonneg (x : ι → ℕ) : 0 ≤ embed x := fun _ => Nat.cast_nonneg _

theorem hull_mem {V : Finset (ι → ℕ)} {v} (hv : v ∈ V) : embed v ∈ hull V :=
  subset_convexHull ℝ _ (Set.mem_image_of_mem _ hv)

theorem compact_hull (V : Finset (ι → ℕ)) : IsCompact (hull V) :=
  (V.finite_toSet.image embed).isCompact_convexHull ℝ

theorem nonneg_hull (V : Finset (ι → ℕ)) : hull V ⊆ Set.Ici 0 := by
  apply convexHull_min _ (convex_Ici _)
  rintro _ ⟨x,_,rfl⟩
  exact embed_nonneg x

/-- Generators need not all be extreme points. -/
structure Poly (ι : Type) where
  verts : Finset (ι → ℕ)
  ne : verts.Nonempty

def Poly.body (P : Poly ι) := hull P.verts

theorem Poly.compact (P : Poly ι) : IsCompact P.body := compact_hull _
theorem Poly.conv (P : Poly ι) : Convex ℝ P.body := convex_convexHull _ _
theorem Poly.pos (P : Poly ι) : P.body ⊆ Set.Ici 0 := nonneg_hull _
theorem Poly.nonempty (P : Poly ι) : P.body.Nonempty := by
  obtain ⟨v,hv⟩ := P.ne
  exact ⟨_,hull_mem hv⟩

theorem peel_sum {E : Type} [AddCommGroup E] [Module ℝ E] (T : Finset E)
    (y : E) (hy : y ∈ convexHull ℝ (T : Set E)) (n : ℕ) (hn : T.card ≤ n) :
    ∃ v ∈ T, ∃ z ∈ convexHull ℝ (T : Set E), ((n : ℝ) + 1) • y = v + (n : ℝ) • z := by
  classical
  rw [Finset.convexHull_eq] at hy
  obtain ⟨w,hw,he,rfl⟩ := hy
  rw [centerMass_eq_of_sum_1 _ _ he]
  have ht : T.Nonempty := nonempty_of_ne_empty (by intro h; simp [h] at he)
  have hn' : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (card_pos.mpr ht) hn
  let u (i : E) := ((n : ℝ) + 1) * w i
  have hu : ∑ i ∈ T, u i = (n : ℝ) + 1 := by simp [u,← mul_sum,he]
  obtain ⟨v,hv,h⟩ : ∃ v ∈ T, 1 ≤ u v := by
    by_contra! hf
    have hlt := sum_lt_sum_of_nonempty ht hf
    rw [hu, sum_const, nsmul_eq_mul, mul_one] at hlt
    linarith [show (T.card : ℝ) ≤ n by exact_mod_cast hn]
  let r (i : E) := u i - if i = v then 1 else 0
  have hr (i) (hi : i ∈ T) : 0 ≤ r i := by
    by_cases hi' : i = v
    · subst i; simpa [r] using sub_nonneg.mpr h
    simp only [r, ite_eq_right hi', sub_zero]
    exact mul_nonneg (by positivity) (hw i hi)
  have hs : ∑ i ∈ T, r i = (n : ℝ) := by simp [r,sum_sub_distrib,hu,hv]
  refine ⟨v,hv,T.centerMass r id, T.centerMass_mem_convexHull hr (hs.symm ▸ hn')
    (fun _ hi => hi), ?_⟩
  rw [centerMass,hs,smul_inv_smul₀ hn'.ne',smul_sum]
  simp [r,sub_smul,sum_sub_distrib,ite_smul,hv,u,smul_smul]

theorem Poly.peel (P : Poly ι) (n : ℕ) (hn : P.verts.card ≤ n)
    {x : ι → ℝ} (hx : x ∈ ((n:ℝ) + 1) • P.body) :
    ∃ v ∈ P.verts, ∃ y ∈ (n:ℝ) • P.body, x = embed v + y := by
  classical
  obtain ⟨z,hz,rfl⟩ := Set.mem_smul_set.mp hx
  let T := P.verts.image embed
  have e : convexHull ℝ (T : Set (ι → ℝ)) = P.body := by simp [T, Poly.body,hull]
  obtain ⟨v,hv,u,hu,eq⟩ := peel_sum T z (e.symm ▸ hz) n (card_image_le.trans hn)
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  rw [e] at hu
  exact ⟨a,ha,_,Set.smul_mem_smul_set hu,eq⟩

def step (i : ι) := Finsupp.single i (1 : ℕ)

variable [Fintype ι]

def region (P : ι → Poly ι) (n : ι →₀ ℕ) : Set (ι → ℝ) :=
  ∑ i, (n i : ℝ) • (P i).body

def cell (P : ι → Poly ι) (B : Set (ι → ℝ)) (n : ι →₀ ℕ) := B + region P n

omit [Fintype ι] in
theorem compact_sum (P : ι → Set (ι → ℝ)) (h : ∀ i, IsCompact (P i)) (s : Finset ι) :
    IsCompact (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact isCompact_singleton
  | @insert i s hi ih => rw [sum_insert hi]; exact (h i).add ih

omit [Fintype ι] in
theorem positive_sum (P : ι → Set (ι → ℝ)) (h : ∀ i, P i ⊆ Set.Ici 0) (s : Finset ι) :
    (∑ i ∈ s, P i) ⊆ Set.Ici 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl)
  | @insert i s hi ih =>
    rw [sum_insert hi]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact Set.mem_Ici.mpr (add_nonneg (Set.mem_Ici.mp (h i hx)) (Set.mem_Ici.mp (ih hy)))

variable (P : ι → Poly ι) {B : Set (ι → ℝ)}

theorem cell_compact (hB : IsCompact B) (n : ι →₀ ℕ) : IsCompact (cell P B n) :=
  hB.add (compact_sum _ (fun i => (P i).compact.smul (n i : ℝ)) univ)

theorem cell_pos (hB : B ⊆ Set.Ici 0) (n : ι →₀ ℕ) : cell P B n ⊆ Set.Ici 0 := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  change 0 ≤ x + y
  apply add_nonneg (Set.mem_Ici.mp (hB hx))
  apply Set.mem_Ici.mp
  refine positive_sum _ ?_ univ hy
  intro i z hz
  obtain ⟨a,ha,rfl⟩ := Set.mem_smul_set.mp hz
  exact Set.mem_Ici.mpr (smul_nonneg (Nat.cast_nonneg _) (Set.mem_Ici.mp ((P i).pos ha)))

theorem region_add (n k : ι →₀ ℕ) : region P (n+k) = region P n + region P k := by
  unfold region
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by
    rw [Finsupp.add_apply,Nat.cast_add,(P i).conv.add_smul (by positivity) (by positivity)]

theorem region_step (i : ι) : region P (step i) = (P i).body := by
  classical
  rw [region,sum_eq_single i]
  · simp [step]
  · intro j _ h
    simp only [step,Finsupp.single_apply, ite_eq_right (Ne.symm h), Nat.cast_zero]
    exact Set.zero_smul_set (P j).nonempty
  · simp

theorem cell_step (n : ι →₀ ℕ) (i : ι) :
    cell P B (n + step i) = cell P B n + (P i).body := by
  rw [cell,region_add,region_step,← add_assoc]; rfl

theorem cell_peel (hB : B ⊆ Set.Ici 0) (n : ι →₀ ℕ) (i : ι) (h : (P i).verts.card ≤ n i)
    {x : ι → ℕ} (hx : embed x ∈ cell P B (n + step i)) :
    ∃ v ∈ (P i).verts, ∃ a : ι → ℕ, embed a ∈ cell P B n ∧ x = a + v := by
  classical
  let D := B + ∑ j ∈ univ.erase i, (n j : ℝ) • (P j).body
  have e : cell P B n = D + (n i : ℝ) • (P i).body := by
    simp only [D,add_assoc,sum_erase_add _ _ (mem_univ i),cell,region]
  have es : (n i : ℝ) • (P i).body + (P i).body =
      ((n i : ℝ)+1) • (P i).body := by
    rw [(P i).conv.add_smul (Nat.cast_nonneg _) zero_le_one,one_smul]
  rw [cell_step,e,add_assoc,es] at hx
  obtain ⟨d,hd,z,hz,he⟩ := Set.mem_add.mp hx
  obtain ⟨v,hv,y,hy,rfl⟩ := (P i).peel _ h hz
  have hm : d+y ∈ cell P B n := e.symm ▸ Set.add_mem_add hd hy
  have eq : d+y + embed v = embed x := by rw [← he]; abel
  have hl : v ≤ x := by
    have hle : embed v ≤ embed x := by
      rw [← eq]; exact le_add_of_nonneg_left (cell_pos P hB n hm)
    exact fun j => Nat.cast_le.mp (hle j : (v j : ℝ) ≤ x j)
  refine ⟨v,hv,x-v,?_,(tsub_add_cancel_of_le hl).symm⟩
  have := congrArg embed (tsub_add_cancel_of_le hl)
  rw [embed_add] at this
  rwa [add_right_cancel (this.trans eq.symm)]

end AlgebraicLifting.MixedVolume
