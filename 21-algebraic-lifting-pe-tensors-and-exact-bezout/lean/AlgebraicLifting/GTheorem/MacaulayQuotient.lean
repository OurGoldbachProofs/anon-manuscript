import AlgebraicLifting.GTheorem.MacaulayBasis

/-! Multiplication by an arbitrary word descends to the quotient by the Lefschetz class. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem.Macaulay

open Finset Module
open scoped Classical

variable {σ K T ι : Type} [Field K]
variable {F N : T → Finset σ} {q : T → ℝ} {a : Option ι → σ → K}
  [Fintype T] [Fintype σ] [Fintype ι] {k l : ℕ}
variable (S : Shell F N q) (hs : Parameters F (params a))

abbrev QuotGrade (S : Shell F N q) (hs : Parameters F (params a)) (k : ℕ) :=
  grade F N (params a) (k+1) ⧸ LinearMap.range (powerMap S hs k 1)

def element (w : Sym σ (k+1)) : QuotGrade S hs k :=
  (LinearMap.range (powerMap S hs k 1)).mkQ
    ⟨proj F (params a) (word w.toMultiset),word_mem S hs _ w.2⟩

include S hs in
theorem times_mem (w : Multiset σ) (hw : k + w.card = l)
    {x : RingQ F (params a)} (hx : x ∈ grade F N (params a) k) :
    proj F (params a) (word w) * x ∈ grade F N (params a) l := by
  induction hx using Submodule.span_induction with
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨t,rfl⟩ := hx
    rw [shellBasis,← map_mul,← word_add]
    exact word_mem S hs _ (by rw [Multiset.card_add,card_val,t.property,add_comm,hw])

def times (w : Multiset σ) (hw : k + w.card = l) :
    grade F N (params a) k →ₗ[K] grade F N (params a) l :=
  (LinearMap.mulLeft K (proj F (params a) (word w))).restrict
    (fun _ hx => times_mem S hs w hw hx)

theorem compatible (w : Multiset σ) (hw : k + w.card = l) :
    LinearMap.range (powerMap S hs k 1) ≤
    (LinearMap.range (powerMap S hs l 1)).comap
      (times S hs w (show k + 1 + w.card = l + 1 by omega)) := by
  rintro _ ⟨x,rfl⟩
  refine ⟨times S hs w hw x,Subtype.ext ?_⟩
  exact mul_left_comm (ell F a ^ 1) (proj F (params a) (word w)) x.val

def push (w : Multiset σ) (hw : k + w.card = l) :
    QuotGrade S hs k →ₗ[K] QuotGrade S hs l :=
  Submodule.mapQ _ _ _ (compatible S hs w hw)

def extend (w : Multiset σ) (hw : k + w.card = l) (m : Sym σ (k+1)) :
    Sym σ (l+1) := ⟨w + m.toMultiset,by rw [Multiset.card_add,show m.toMultiset.card = k + 1 from m.2]; omega⟩

theorem push_element (w : Multiset σ) (hw : k + w.card = l) (m : Sym σ (k+1)) :
    push S hs w hw (element S hs m) = element S hs (extend w hw m) := by
  unfold push element
  simp only [Submodule.mkQ_apply,Submodule.mapQ_apply]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  change proj F (params a) (word w) * proj F (params a) (word m.toMultiset) =
    proj F (params a) (word (w + m.toMultiset))
  rw [word_add,map_mul]

theorem elements_span (k : ℕ) :
    Submodule.span K (Set.range (element S hs (k := k))) = ⊤ := by
  let L := LinearMap.range (powerMap S hs k 1)
  let f : Step N (k+1) → grade F N (params a) (k+1) :=
    fun t => ⟨shellBasis F N (params a) (k+1) t,Submodule.subset_span (Set.mem_range_self _)⟩
  apply top_unique
  intro z _
  obtain ⟨x,rfl⟩ := L.mkQ_surjective z
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp x.property
  have he : ∑ t, c t • f t = x := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,f] using hc
  rw [← he,map_sum]
  apply Submodule.sum_mem
  intro t _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨⟨(N t.val).val,(card_val _).trans t.property⟩,rfl⟩)

theorem extends_order (w : Multiset σ) (hw : k + w.card = l)
    {m n : Sym σ (k+1)} (h : exponent m < exponent n) :
    exponent (extend w hw m) < exponent (extend w hw n) := by
  change key (w + m.toMultiset) < key (w + n.toMultiset)
  rw [key_add,key_add]
  exact add_lt_add_right h _

theorem standard_divisor (w : Multiset σ) (hw : k + w.card = l) (m : Sym σ (k+1))
    (h : standard K (element S hs) exponent (extend w hw m)) :
    standard K (element S hs) exponent m := by
  intro hn
  apply h
  rw [← push_element]
  let D := Submodule.span K (preceding (element S hs) exponent (extend w hw m))
  have hm : Submodule.span K (preceding (element S hs) exponent m) ≤
      D.comap (push S hs w hw) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,hn',rfl⟩
    change push S hs w hw (element S hs n) ∈ D
    rw [push_element]
    exact Submodule.subset_span ⟨extend w hw n,extends_order w hw hn',rfl⟩
  exact hm hn

end AlgebraicLifting.GTheorem.Macaulay
