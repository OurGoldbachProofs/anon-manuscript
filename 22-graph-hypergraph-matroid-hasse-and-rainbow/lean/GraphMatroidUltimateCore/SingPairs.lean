import GraphMatroidUltimateCore.SingSwitch

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

variable {f : FlatMap p} {x y : V (ZMod p)}

theorem oppositeSupport (h : pattern f x y) : pattern (switchMap false f) (-y) (-x) := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨(switchBase false f (x,u)).2,congrArg Prod.fst (switchEval false f (x,u))⟩

theorem lastSupport (h : pattern f x y) : pattern (switchMap true f) (x+y) (-y) := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨(switchBase true f (x,u)).2,congrArg Prod.fst (switchEval true f (x,u))⟩

theorem switchSpread (b : Bool) (h : spreadPattern (pattern f)) :
    spreadPattern (pattern (switchMap b f)) := by
  intro d hd
  obtain ⟨⟨u,v,w,hu,hv,ne⟩,⟨a,c,e,ha,hc,nc⟩,⟨z,x,y,hx,hy,nx⟩⟩ := h d hd
  have hn (x : V K) : dot d (-x) = -(dot d x) := by simp [dot]; ring
  have hs (x y : V K) : dot d (x+y) = dot d x + dot d y := by simp [dot]; ring
  have hm (x y : V K) : dot d (x-y) = dot d x - dot d y := by simp [dot]; ring
  cases b
  · refine ⟨⟨_,_,_,oppositeSupport ha,oppositeSupport hc,by simp [hn]; assumption⟩,
      ⟨_,_,_,oppositeSupport hu,oppositeSupport hv,by simp [hn]; assumption⟩,?_⟩
    refine ⟨-z,-(z-x),-(z-y),?_,?_,?_⟩
    · rw [show -z - -(z-x) = -x by abel]; exact oppositeSupport hx
    · rw [show -z - -(z-y) = -y by abel]; exact oppositeSupport hy
    · simp [hm]; assumption
  · refine ⟨?_,⟨_,_,_,lastSupport ha,lastSupport hc,by simp [hs]; assumption⟩,?_⟩
    · refine ⟨z,-(z-x),-(z-y),?_,?_,by simp [hm]; assumption⟩
      · simpa only [add_sub_cancel] using lastSupport hx
      · simpa only [add_sub_cancel] using lastSupport hy
    · refine ⟨u,u+v,u+w,?_,?_,by simp [hs]; assumption⟩
      · rw [show u-(u+v) = -v by abel]; exact lastSupport hu
      · rw [show u-(u+w) = -w by abel]; exact lastSupport hv

end
end GraphMatroidUltimate
