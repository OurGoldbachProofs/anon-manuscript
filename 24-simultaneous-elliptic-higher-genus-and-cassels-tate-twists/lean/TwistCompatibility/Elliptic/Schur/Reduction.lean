import TwistCompatibility.Elliptic.Schur.Affine

noncomputable section
namespace TwistCompatibility.Elliptic.Ports
open TwistCompatibility.Upstream.Graph
open TwistCompatibility.Upstream.Graph.Data

variable {K : Type} [Field K] {k n m r : ℕ} (P : Ports K n)

theorem shift_shift (a b : K) : (P.shift a).shift b = P.shift (a+b) := by
  simp [shift,add_smul,add_assoc]

theorem shift_zero : P.shift 0 = P := by simp [shift]

variable [CharP K 2] (D : Data K k) (f : Fin k → K) (u : Split k m r)

theorem schur_output (he : ∀ i, D.e (left u i) = 0)
    (hd : IsUnit (D.pivot u).det) (p : Fin n → K) (v : Fin k → V K)
    (hv : ∀ i, row (D.W (left u i)) v = f (left u i) • P.c p)
    (ho : P.output D f p v) :
    (P.shift (correction D f u)).output (D.reduced u he) (residual D f u) p (v ∘ right u) := by
  obtain ⟨hE,hF⟩ := ho
  rw [split_row u D.e,
    show row (D.e ∘ left u) (v ∘ left u) = 0 by simp [row,he],zero_add] at hE
  rw [output_correction D f u he hd _ _ hv] at hF
  refine ⟨hE,?_⟩
  change row (residual D f u) (v ∘ right u) = P.F p + correction D f u • P.c p
  rw [← hF]
  ext j
  simp only [Pi.add_apply,CharTwo.add_cancel_right]

theorem schur_back (he : ∀ i, D.e (left u i) = 0)
    (hd : IsUnit (D.pivot u).det) (hs : ∀ i, D.s i = 0)
    (hz : (P.shift (correction D f u)).Avoid (D.reduced u he) (residual D f u)) :
    P.Avoid D f := by
  obtain ⟨z,hz⟩ := hz
  refine ⟨extendZero u z,?_⟩
  intro p v ho hv
  have hl (i : Fin m) : row (D.W (left u i)) v = f (left u i) • P.c p := by
    apply P.remove_zero D f _ p v (he i) (hs _)
    simpa only [extendZero,left,Equiv.symm_apply_apply,Sum.elim_inl] using hv (left u i)
  have hh (i : Fin r) :
      (P.shift (correction D f u)).site (D.reduced u he) (residual D f u) p (v ∘ right u) i (z i) := by
    unfold site
    rw [input_correction P D f u he hd p v hl]
    have hr := hv (right u i)
    rw [show extendZero u z (right u i) = z i by simp [extendZero,right]] at hr
    exact hr
  obtain ⟨hr,hp⟩ := hz p (v ∘ right u) (P.schur_output D f u he hd p v hl ho) hh
  refine ⟨?_,hp⟩
  have hleft := solve_affine D f u hd _ _ hl
  rw [hr,hp,map_zero] at hleft
  simp [row] at hleft
  funext i
  obtain ⟨a|b,rfl⟩ := u.surjective i
  · exact (congrFun hleft a).trans (zero_add 0)
  · exact congrFun hr b

/-- A pivot among the lower rows preserves the upper-only support
condition. In this case the output correction vanishes. -/
theorem upper_pivot (he : ∀ i, D.e (left u i) = 0) (hf : upper D f) :
    correction D f u = 0 ∧ upper (D.reduced u he) (residual D f u) := by
  have hz : f ∘ left u = 0 := funext fun i => hf.2 _ (he i)
  have hg : solved D f u = 0 := by simp [solved,hz]
  rw [correction,residual,hg,Matrix.mulVec_zero,add_zero,dotProduct_zero]
  refine ⟨rfl,?_,fun i hi => hf.2 _ hi⟩
  obtain ⟨i,hi⟩ := hf.1
  obtain ⟨a|b,rfl⟩ := u.surjective i
  · exact (hi (hf.2 _ (he a))).elim
  · exact ⟨b,hi⟩

theorem pivot_test (he : ∀ i, D.e (left u i) = 0)
    (ht : (∀ b, (P.shift b).regular) ∨ (P.vertical ∧ upper D f)) :
    (∀ b, ((P.shift (correction D f u)).shift b).regular) ∨
      ((P.shift (correction D f u)).vertical ∧ upper (D.reduced u he) (residual D f u)) := by
  rcases ht with ht | ⟨hp,hf⟩
  · exact Or.inl (fun b => by rw [shift_shift]; apply ht)
  obtain ⟨hc,hu⟩ := upper_pivot D f u he hf
  rw [hc,shift_zero]
  exact Or.inr ⟨hp,hu⟩

/-- Eliminate nonzero lower principal blocks, pivoting at one index if
a diagonal survives and two indices otherwise. An empty residual block
needs no special convention. -/
theorem schur {k n : ℕ} (P : Ports (ZMod 2) n) (D : Data (ZMod 2) k) (f : Fin k → ZMod 2)
    (hyp : ∀ j, ∀ (A : Data (ZMod 2) j) (g : Fin j → ZMod 2) (Q : Ports (ZMod 2) n),
      Normal A → Q.Ready A g → Q.Avoid A g)
    (iso : P.Isotropic) (test : (∀ b, (P.shift b).regular) ∨ (P.vertical ∧ upper D f)) :
    P.Avoid D f := by
  induction k using Nat.strong_induction_on generalizing P with
  | ind k ih =>
    apply P.normalize D f
    let R := D.normalizedData
    have hs : ∀ i, R.s i = 0 := fun _ => rfl
    have ht : (∀ b, (P.shift b).regular) ∨ (P.vertical ∧ upper R f) := test
    by_cases hw : ∀ i j, R.e i = 0 → R.e j = 0 → R.W i j = 0
    · apply hyp k R f P ⟨hs,hw⟩
      refine ⟨iso,ht.imp_left ?_⟩
      intro ht'
      simpa only [shift_zero] using ht' 0
    obtain ⟨m,hm,p,hp,he,hd⟩ := R.find_pivot hw
    obtain ⟨r,hr,u,hu⟩ := split_exists p hp hm
    subst p
    exact P.schur_back R f u he hd hs
      (ih r hr _ _ _ (P.shift_isotropic iso _) (P.pivot_test R f u he ht))

end TwistCompatibility.Elliptic.Ports
