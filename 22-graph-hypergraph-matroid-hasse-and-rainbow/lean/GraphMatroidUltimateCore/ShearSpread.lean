import GraphMatroidUltimateCore.ShearMatch

/-!
A common nonhorizontal direction cannot survive one shear. Thus on each
axis it suffices to find two different heights at one point. A change in
the initial column height yields such a pair on all three axes.
-/

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def shearVaried (Y : K → V K) : Prop := ∃ i j, (Y i).2 ≠ (Y j).2

theorem shearVisible (d x y b : V K) (hd : d ≠ 0) (h : x.2 ≠ y.2) :
    dot d x ≠ dot d y ∨ dot d (loc 1 b x) ≠ dot d (loc 1 b y) := by
  by_contra! hn
  obtain ⟨he,hf⟩ := hn
  simp [dot,loc,skew] at he hf
  have hu : d.1 = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr h)
    linear_combination hf-he
  have hv : d.2 = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr h)
    rw [hu] at he
    linear_combination he
  exact hd (Prod.ext hu hv)

theorem shearTwo (hp : 5 ≤ p) (z w : ShearChart p) (X Y : K → V K) (s : Pattern K)
    (hs : ∀ q i, s (shearTrack z q (X i)) (shearTrack w q (Y i)))
    (d : V K) (hd : d ≠ 0) (i j : K) (q r : V K)
    (he : shearTrack z q (X i) = shearTrack z r (X j))
    (hn : (shearTrack w q (Y i)).2 ≠ (shearTrack w r (Y j)).2) :
    ∃ x y v, s x y ∧ s x v ∧ dot d y ≠ dot d v := by
  rcases shearVisible d _ _ (w.γ,w.δ) hd hn with h | h
  · exact ⟨_,_,_,hs q i,he.symm ▸ hs r j,h⟩
  · have hq := hs (q+(0,1)) i
    have hr := hs (r+(0,1)) j
    rw [shearTrack_L hp,shearTrack_L hp,he] at hq
    rw [shearTrack_L hp,shearTrack_L hp] at hr
    exact ⟨_,_,_,hq,hr,h⟩

theorem shearTwo_other (hp : 5 ≤ p) (z w : ShearChart p) (X : K → V K) (s : Pattern K)
    (hs : ∀ q i, s (shearTrack z q (X i)) (shearTrack w q 0))
    (d : V K) (hd : d ≠ 0) (hv : shearVaried X) :
    ∃ x y v, s x y ∧ s x v ∧ dot d y ≠ dot d v := by
  obtain ⟨i,j,hij⟩ := hv
  obtain ⟨q,hq⟩ := (shearTrack_bij z (X i)).surjective 0
  obtain ⟨r,hr⟩ := (shearTrack_bij z (X j)).surjective 0
  apply shearTwo hp z w X (fun _ => 0) s hs d hd i j q r (hq.trans hr.symm)
  intro e
  apply hij
  have h := congrArg Prod.snd (hq.trans hr.symm)
  simp only [shearTrack,Prod.snd_zero,zero_add] at h e
  rw [mul_left_cancel₀ w.hc e] at h
  exact add_right_cancel h

theorem shearEdge {a : ShearData p} {Y : K → V K} {π : K → K} (f : FlatMap p)
    (h : shearLaw a f.val Y π) (q : V K) (i : K) :
    pattern f (shearTrack (shearR a) q 0) (shearTrack (shearC a) q (Y i)) :=
  ⟨i + shearPhase (shearR a) (shearTrack (shearR a) q 0),congrArg Prod.fst (h q i)⟩

theorem shearEdgeSym {a : ShearData p} {Y : K → V K} {π : K → K} (hp : 5 ≤ p) (f : FlatMap p)
    (h : shearLaw a f.val Y π) (q : V K) (i : K) :
    pattern f (shearTrack (shearR a) q 0)
      (shearTrack (shearS a) q (Y i) - shearTrack (shearR a) q 0) := by
  have he : shearTrack (shearR a) q 0 + shearTrack (shearC a) q (Y i) =
      shearTrack (shearS a) q (Y i) :=
    congrArg Prod.fst (shearProductAt hp a (Y i) i (π i) q)
  rw [← he,add_sub_cancel_left]
  exact shearEdge f h q i

theorem shearEdge_input {a : ShearData p} {Y : K → V K} {π : K → K}
    (f : FlatMap p) (h : shearLaw a f.val Y π) (x y : V K) (he : pattern f x y) :
    ∃ q i, shearTrack (shearR a) q 0 = x ∧ shearTrack (shearC a) q (Y i) = y := by
  obtain ⟨v,hv⟩ := he
  obtain ⟨⟨q,i⟩,he⟩ := (shearInput a).surjective (x,v)
  refine ⟨q,i,congrArg Prod.fst he,?_⟩
  rw [← he] at hv
  exact (congrArg Prod.fst (h q i)).symm.trans hv

theorem shearSpread {a : ShearData p} {Y : K → V K} {π : K → K} (hp : 5 ≤ p)
    (f : FlatMap p) (h : shearLaw a f.val Y π) :
    spreadPattern (pattern f) ↔ shearVaried Y := by
  constructor
  · intro hf
    obtain ⟨x,y,v,hy,hv,hn⟩ := (hf (0,1) (by simp)).1
    obtain ⟨q,i,hq,rfl⟩ := shearEdge_input f h x y hy
    obtain ⟨r,j,hr,rfl⟩ := shearEdge_input f h x v hv
    obtain rfl := (shearTrack_bij (shearR a) 0).injective (hq.trans hr.symm)
    exact ⟨i,j,fun e => hn (by simp [dot,shearTrack,e])⟩
  · intro hv d hd
    refine ⟨?_,?_,?_⟩
    · obtain ⟨i,j,hn⟩ := hv
      apply shearTwo hp (shearR a) (shearC a) (fun _ => 0) Y (pattern f)
        (shearEdge f h) d hd i j 0 0 rfl
      simpa only [shearTrack_zero] using hn
    · exact shearTwo_other hp (shearC a) (shearR a) Y (fun y x => pattern f x y)
        (shearEdge f h) d hd hv
    · exact shearTwo_other hp (shearS a) (shearR a) Y (fun z x => pattern f x (z-x))
        (shearEdgeSym hp f h) d hd hv

end
end GraphMatroidUltimate
