import TwistCompatibility.Elliptic.Schur.Reduction

noncomputable section
namespace TwistCompatibility.Elliptic.Ports
open TwistCompatibility.Upstream.Graph
open TwistCompatibility.Upstream.Graph.Data

variable {K : Type} [Field K] {k n r : ℕ} (u : Split k 1 r)

theorem split_single (l : Fin k → K) (v : Fin k → V K) :
    row l v = l (left u 0) • v (left u 0) + row (l ∘ right u) (v ∘ right u) := by
  rw [split_row u]
  simp [row]

theorem scale_row (x : K) (a : Fin k → K) (v : Fin k → V K) :
    row (x • a) v = x • row a v := by
  simp [row,Finset.smul_sum,mul_smul]

variable [CharP K 2] (D : Data K k) (f : Fin k → K) (P : Ports K n)

/-- Eliminate the two coordinates consisting of a lower-row site and the
unknown c. Their scalar block has rows (w,1), (1,0). -/
def eliminated (he : D.e (left u 0) = 0) : Data K r where
  e := D.e ∘ right u
  s := D.s ∘ right u
  W := Matrix.of fun i j => D.W (right u i) (right u j) +
    D.W (right u i) (left u 0) * f (right u j) +
    f (right u i) * (D.W (left u 0) (left u 0) * f (right u j) +
      D.W (left u 0) (right u j))
  C := D.C ∘ right u
  line := D.line
  symp i := D.symp _
  reciprocity i j := by
    have ht := D.reciprocity (right u i) (right u j)
    simp only [right,Equiv.apply_eq_iff_eq,Sum.inr.injEq] at ht
    simp only [Matrix.of_apply, Function.comp_apply,← D.zero_symmetric he]
    unfold right at *
    grind

theorem eliminated_input (he : D.e (left u 0) = 0) (p : Fin n → K) (v : Fin k → V K)
    (hp : P.h = 0)
    (hv : v (left u 0) = row (f ∘ right u) (v ∘ right u))
    (hc : P.c p = row (D.W (left u 0)) v) (i : Fin r) :
    row ((eliminated u D f he).W i) (v ∘ right u) = P.input D f p v (right u i) := by
  change row ((D.W (right u i) ∘ right u) +
    D.W (right u i) (left u 0) • (f ∘ right u) +
    f (right u i) • (D.W (left u 0) (left u 0) • (f ∘ right u) +
      (D.W (left u 0) ∘ right u))) (v ∘ right u) = _
  rw [row_add_scalars,row_add_scalars,scale_row,scale_row,row_add_scalars,scale_row,
    ← hv, input, hp, LinearMap.zero_apply, smul_zero,add_zero,hc,
    split_single u (D.W (right u i)),split_single u (D.W (left u 0))]
  rw [add_comm (row _ _)]

theorem vertical_back (hp : P.vertical) (he : D.e (left u 0) = 0)
    (hf : f (left u 0) = 1) (hs : D.s (left u 0) = 0)
    (z : Fin r → K) (hz : (eliminated u D f he).Good z) :
    P.Good D f (extendZero u z) := by
  intro p v ho h
  obtain ⟨_,hE,hF,hh,hi⟩ := hp
  obtain ⟨h₁,h₂⟩ := ho
  rw [hE,LinearMap.zero_apply,split_single u,he,zero_smul,zero_add] at h₁
  rw [hF,LinearMap.zero_apply,split_single u,hf,one_smul] at h₂
  have hv : v (left u 0) = row (f ∘ right u) (v ∘ right u) := by
    ext j
    exact CharTwo.add_eq_zero.mp (congrFun h₂ j)
  have hc : P.c p = row (D.W (left u 0)) v := by
    have h' := h (left u 0)
    rw [show extendZero u z (left u 0) = 0 by simp [extendZero,left]] at h'
    rw [P.remove_zero D f _ _ _ he hs h',hf,one_smul]
  have hr : v ∘ right u = 0 := by
    apply hz
    · exact ⟨0,h₁.trans (zero_smul K D.line).symm⟩
    intro i
    unfold Data.Satisfies
    rw [eliminated_input u D f P he p v hh hv hc]
    have h' := h (right u i)
    rw [show extendZero u z (right u i) = z i by simp [extendZero,right]] at h'
    exact h'
  have hz' : v = 0 := by
    funext i
    obtain ⟨a|b,rfl⟩ := u.surjective i
    · have ha : a = 0 := Subsingleton.elim _ _
      subst a
      rw [hr] at hv
      simpa [left,row] using hv
    · exact congrFun hr b
  refine ⟨hz',hi ?_⟩
  simp [hc,hz',row]

theorem lowerLine {k n : ℕ} (P : Ports (ZMod 2) n) (D : Data (ZMod 2) k)
    (f : Fin k → ZMod 2) (h : P.vertical) (hl : ∃ i, f i ≠ 0 ∧ D.e i = 0) :
    P.Avoid D f := by
  obtain ⟨i,hf,he⟩ := hl
  obtain ⟨r,_,u,hu⟩ := split_exists (fun _ : Fin 1 => i)
    (fun _ _ _ => Subsingleton.elim _ _) (by decide)
  have hi : left u 0 = i := congrFun hu 0
  subst i
  have he' : D.normalizedData.e (left u 0) = 0 := he
  have hf' : f (left u 0) = 1 := (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ hf
  obtain ⟨z,hz⟩ := TwistCompatibility.Upstream.Frequency.universalBinary_closed r
    (eliminated u D.normalizedData f he')
  exact P.normalize D f ⟨_,vertical_back u D.normalizedData f P h he' hf' rfl z hz⟩

end TwistCompatibility.Elliptic.Ports
