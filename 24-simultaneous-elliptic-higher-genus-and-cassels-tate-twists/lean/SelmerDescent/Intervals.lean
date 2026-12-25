import SelmerDescent.Weil
import SelmerDescent.Parity
import SelmerDescent.Cocycle
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Intervals
open Module LinearMap
noncomputable section

variable {V : Type} [AddCommGroup V] [Module F V]
local notation "Forms" => LinearMap.BilinForm F V

def rad (B : Forms) (K : Submodule F V) := K ⊓ B.orthogonal K
def Alt (B : Forms) : Prop := ∀ x, B x x = 0

lemma smaller {B : Forms} (alt : Alt B) {K : Submodule F V}
    {x y : V} (hx : x ∈ K) (hy : y ∈ K) (hxy : B x y = 1) :
    rad B (K ⊓ ker (B x)) = rad B K ⊔ F ∙ x := by
  let H := K ⊓ ker (B x)
  have sym := Cocycle.symmetry B alt
  have xx : x ∈ rad B H :=
    ⟨⟨hx,alt x⟩, BilinForm.mem_orthogonal_iff.mpr fun z hz => (sym z x).trans hz.2⟩
  apply le_antisymm
  · intro z hz
    let c := B y z
    refine Submodule.mem_sup.mpr ⟨z - c • x, ⟨K.sub_mem hz.1.1 (K.smul_mem _ hx), ?_⟩,
      c • x, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x), sub_add_cancel _ _⟩
    apply BilinForm.mem_orthogonal_iff.mpr
    intro u hu
    have h : u - B x u • y ∈ H :=
      ⟨K.sub_mem hu (K.smul_mem _ hy), mem_ker.mpr (by simp [hxy])⟩
    have e := BilinForm.mem_orthogonal_iff.mp hz.2 _ h
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at e
    simpa only [map_sub, map_smul, smul_eq_mul, c, sym u x, mul_comm (B y z)] using e
  · apply sup_le _ (Submodule.span_le.mpr (by rintro _ (rfl : _ = x); exact xx))
    intro z hz
    exact ⟨⟨hz.1, BilinForm.mem_orthogonal_iff.mp hz.2 _ hx⟩,
      BilinForm.orthogonal_le (show H ≤ K from inf_le_left) hz.2⟩

variable [FiniteDimensional F V]

theorem alternating_rank {B : Forms} (alt : Alt B) (K : Submodule F V) :
    ∃ b : ℕ, finrank F K = finrank F (rad B K) + 2*b := by
  by_cases e : K ≤ B.orthogonal K
  · exact ⟨0,by rw [rad,inf_eq_left.mpr e]; simp⟩
  obtain ⟨x,hx,h⟩ := IsConcreteLE.not_le_iff_exists.mp e
  rw [BilinForm.mem_orthogonal_iff] at h
  push Not at h
  obtain ⟨y,hy,h⟩ := h
  have hxy : B x y = 1 := (Cocycle.symmetry B alt x y).trans
    (((by decide : ∀ z : F, z = 0 ∨ z = 1) _).resolve_left h)
  have out : x ∉ rad B K := fun z => h (BilinForm.mem_orthogonal_iff.mp z.2 y hy)
  have d : finrank F ↥(K ⊓ ker (B x)) + 1 = finrank F K := Parity.hyperplane K (B x) (fun he => h ((Cocycle.symmetry B alt y x).trans (he hy)))
  obtain ⟨b,hb⟩ := alternating_rank alt (K ⊓ ker (B x))
  rw [smaller alt hx hy hxy, Submodule.finrank_sup_span_singleton out] at hb
  exact ⟨b+1, by omega⟩
termination_by finrank F K
decreasing_by omega

def rk (B : Forms) := finrank F (range B)

theorem even_rank {B : Forms} (h : Alt B) : ∃ b : ℕ, rk B = 2*b := by
  obtain ⟨b,hb⟩ := alternating_rank h ⊤
  have e : rad B ⊤ = ker B := by
    ext x
    simp only [rad, top_inf_eq, BilinForm.mem_orthogonal_iff, Submodule.mem_top,
      forall_const, mem_ker]
    exact ⟨fun a => LinearMap.ext fun y => (Cocycle.symmetry B h x y).trans (a y),
      fun a y => (Cocycle.symmetry B h y x).trans (DFunLike.congr_fun a y)⟩
  rw [e,finrank_top] at hb
  have a := B.finrank_range_add_finrank_ker
  exact ⟨b,by unfold rk; omega⟩

lemma subadd (B C : Forms) : rk (B+C) ≤ rk B + rk C := by
  have h := Submodule.finrank_mono (LinearMap.range_add_le B C)
  have e := Submodule.finrank_sup_add_finrank_inf_eq (range B) (range C)
  unfold rk
  omega

def wedge (a b : Dual F V) : Forms := a.smulRight b + b.smulRight a

lemma wedge_bound (a b : Dual F V) : rk (wedge a b) ≤ 2 := by
  have bound (x y : Dual F V) : rk (x.smulRight y) ≤ 1 := by
    have inc : range (x.smulRight y) ≤ range (LinearMap.id (R := F) (M := F) |>.smulRight y) := by
      rintro _ ⟨z,rfl⟩
      exact ⟨x z,rfl⟩
    exact (Submodule.finrank_mono inc).trans (by
      simpa using (LinearMap.id (R := F) (M := F) |>.smulRight y).finrank_range_le)
  exact (subadd _ _).trans (Nat.add_le_add (bound a b) (bound b a))


variable {ι : Type} (a b : ι → Dual F V)
def directions := Submodule.span F (Set.range fun i => wedge (a i) (b i))

omit [FiniteDimensional F V] in
lemma direction_alt {D : Forms} (h : D ∈ directions a b) : Alt D := by
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    intro z
    simp [wedge,mul_comm,twice]
  | zero => intro z; simp
  | add _ _ _ _ hx hy => intro z; simp [hx z,hy z]
  | smul _ _ _ hx => intro z; simp [hx z]

/-- Every even intermediate rank occurs, without a spanning hypothesis on the columns. -/
theorem no_gaps (M : Forms) (hm : Alt M) (D : Forms) (hd : D ∈ directions a b)
    (j : ℕ) (low : rk M ≤ 2*j) (high : 2*j ≤ rk (M+D)) :
    ∃ E ∈ directions a b, rk (M+E) = 2*j := by
  by_contra! bad
  have start : rk M ≠ 2*j := by simpa using bad 0 (directions a b).zero_mem
  have stable (C : Forms) (hc : C ∈ directions a b) :
      ∀ E ∈ directions a b, rk (M+E) < 2*j → rk (M+(E+C)) < 2*j := by
    induction hc using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i,rfl⟩ := h
      intro E he ht
      have ae : Alt (M+E) := by intro z; simp [hm z, direction_alt a b he z]
      obtain ⟨l,hl⟩ := even_rank ae
      have bd := (subadd (M+E) (wedge (a i) (b i))).trans
        (Nat.add_le_add_left (wedge_bound _ _) _)
      have ne := bad (E+wedge (a i) (b i)) ((directions a b).add_mem he (Submodule.subset_span ⟨i,rfl⟩))
      rw [add_assoc] at bd
      change rk (M + (E + wedge (a i) (b i))) < 2*j
      omega
    | zero => simp
    | add X Y hx _ ix iy =>
      intro E he ht
      rw [← add_assoc E]
      exact iy _ ((directions a b).add_mem he hx) (ix E he ht)
    | smul c X _ ix =>
      rcases (by decide : ∀ t : F, t = 0 ∨ t = 1) c with e|e
      · simp [e]
      simpa only [e,one_smul] using ix
  have h := stable D hd 0 (directions a b).zero_mem (by simpa using lt_of_le_of_ne low start)
  rw [zero_add] at h
  exact (not_lt.mpr high) h

set_option maxHeartbeats 600000 in
theorem interval (M : Forms) (hm : Alt M) {P Q : Forms}
    (hp : P ∈ directions a b) (hq : Q ∈ directions a b)
    (j : ℕ) (lo : rk (M+P) ≤ 2*j) (hi : 2*j ≤ rk (M+Q)) :
    ∃ E ∈ directions a b, rk (M+E) = 2*j := by
  have alt : Alt (M+P) := by intro z; simp [hm z, direction_alt a b hp z]
  have pp : P + P = 0 := by ext x y; simp [twice]
  have hpq : P+Q ∈ directions a b := (directions a b).add_mem hp hq
  have hh : 2*j ≤ rk (M+P+(P+Q)) := by
    rw [add_assoc, ← add_assoc P, pp, zero_add]
    exact hi
  obtain ⟨D,hd,h⟩ := no_gaps a b (M+P) alt (P+Q) hpq j lo hh
  exact ⟨P+D, (directions a b).add_mem hp hd, by rw [← add_assoc]; exact h⟩

end
end SelmerDescent.Intervals
