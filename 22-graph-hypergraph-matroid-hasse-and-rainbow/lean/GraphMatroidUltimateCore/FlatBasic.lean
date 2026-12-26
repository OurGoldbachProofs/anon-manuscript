import GraphMatroidUltimateCore.FlatGroup

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
variable {f : FlatMap p} {i j : CubeKey (ZMod p)}

theorem flatKernel (hf : spreadPattern (pattern f)) (hi : flatStable f i)
    (hh : i.h = 0) (ha : i.a = 0) (hb : i.b = 0) : i = cubeId K := by
  let d : V K := (i.l,i.m)
  have h (x : V K) (r : K) :
      f.val (x,r+(i.u+dot d x)) =
        ((f.val (x,r)).1,(f.val (x,r)).2+(i.w+dot d (f.val (x,r)).1)) := by
    simpa [cubeRow,cubeCol,cubeStep,hh,ha,hb,loc_zero,d,dot,add_comm,add_left_comm,add_assoc]
      using hi (x,r)
  have he (x y z : V K) (hy : pattern f x y) (hz : pattern f x z) (ne : y ≠ z) :
      i.u+dot d x = 0 ∧ i.w+dot d y = 0 ∧ i.w+dot d z = 0 := by
    obtain ⟨r,rfl⟩ := hy
    obtain ⟨s,rfl⟩ := hz
    have h0 : i.u+dot d x = 0 := by
      by_contra hn
      exact ne (walk (fun t => (f.val (x,t)).1) _ hn (fun t => by rw [h]) r s)
    have hc (t : K) : i.w+dot d (f.val (x,t)).1 = 0 := by
      have hu := h x t
      rw [h0,add_zero] at hu
      exact add_left_cancel ((congrArg Prod.snd hu).symm.trans (add_zero _).symm)
    exact ⟨h0,hc r,hc s⟩
  have hd : d = 0 := by
    by_contra hn
    obtain ⟨x,y,z,hy,hz,ne⟩ := (hf d hn).1
    obtain ⟨_,e,g⟩ := he x y z hy hz (fun h' => ne (congrArg (dot d) h'))
    exact ne (add_left_cancel (e.trans g.symm))
  obtain ⟨x,y,z,hy,hz,ne⟩ := (hf (0,1) (by simp)).1
  obtain ⟨hu,hw,_⟩ := he x y z hy hz (fun h' => ne (congrArg (dot (0,1)) h'))
  simp [hd,dot] at hu hw
  have hl : i.l = 0 := congrArg Prod.fst hd
  have hm : i.m = 0 := congrArg Prod.snd hd
  apply (cubeTuple K).injective
  simp [cubeTuple,cubeId,hh,ha,hb,hu,hw,hl,hm]

theorem flatRightSize (g : Point K → Point K) (hg : Injective g) (y : V K)
    (D : V K → Prop) (hd : ∀ x, D x → ∃ t, (g (x,t)).1 = y) : Nat.card {x // D x} ≤ p := by
  choose t ht using fun x : {x // D x} => hd x.val x.property
  let r (x : {x // D x}) := (g (x.val,t x)).2
  have hi : Injective r := by
    intro a b he
    have e : g (a.val,t a) = g (b.val,t b) := Prod.ext ((ht a).trans (ht b).symm) he
    exact Subtype.ext (congrArg Prod.fst (hg e))
  simpa using Nat.card_le_card_of_injective r hi

theorem flatLine (D : V K → Prop) (small : Nat.card {x // D x} ≤ p)
    (v y z : V K) (hv : v ≠ 0) (hy : D y) (hz : D z) (step : ∀ x, D x → D (x+v)) :
    dot (-v.2,v.1) y = dot (-v.2,v.1) z := by
  let g (a : K) : V K := y+a • v
  have h (n : ℕ) : D (g n) := by
    induction n with
    | zero => simpa [g] using hy
    | succ n ih =>
      rw [Nat.cast_succ,show g ((n : K)+1) = g n + v by simp [g,add_smul,add_assoc]]
      exact step _ ih
  have hg (a : K) : D (g a) := by simpa using h a.val
  let m : K → {x // D x} := fun a => ⟨g a,hg a⟩
  have hi : Injective m := by
    intro a b e
    have eq : a • v = b • v := add_left_cancel (show y+a • v = y+b • v from congrArg Subtype.val e)
    exact smul_left_injective K hv eq
  obtain ⟨a,ha⟩ := (hi.bijective_of_nat_card_le (by simpa using small)).surjective ⟨z,hz⟩
  obtain rfl : g a = z := congrArg Subtype.val ha
  simp [g,dot]
  ring

theorem flatPerp {v : V K} (hv : v ≠ 0) : ((-v.2,v.1) : V K) ≠ 0 := by
  intro e
  exact hv (Prod.ext (congrArg Prod.snd e) (neg_eq_zero.mp (congrArg Prod.fst e)))

theorem flatTranslate (hp : 5 ≤ p) (hi : flatStable f i) (hh : i.h = 0)
    (x y : V K) (h : pattern f x y) : pattern f (x+i.a) (y+i.b) := by
  simpa [hh,loc,skew] using flatStep hp hi h

theorem flatNoRow (hp : 5 ≤ p) (f : FlatMap p) (hf : spreadPattern (pattern f))
    (i : CubeKey K) (hi : flatStable f i) (hh : i.h = 0) (ha : i.a = 0) : i = cubeId K := by
  apply flatKernel hf hi hh ha
  by_contra hn
  obtain ⟨x,y,z,hy,hz,ne⟩ := (hf _ (flatPerp hn)).1
  apply ne
  exact flatLine (pattern f x) (rowSize (g := factor 0 0) ⟨f,rfl⟩ x) i.b y z hn hy hz
    (fun t ht => by simpa [ha] using flatTranslate hp hi hh x t ht)

theorem flatNoCol (hp : 5 ≤ p) (f : FlatMap p) (hf : spreadPattern (pattern f))
    (i : CubeKey K) (hi : flatStable f i) (hh : i.h = 0) (hb : i.b = 0) : i = cubeId K := by
  apply flatNoRow hp f hf i hi hh
  by_contra hn
  obtain ⟨y,x,z,hx,hz,ne⟩ := (hf _ (flatPerp hn)).2.1
  apply ne
  exact flatLine (fun t => pattern f t y) (flatRightSize _ f.property.1 y _ (fun _ h => h))
    i.a x z hn hx hz (fun t ht => by simpa [hb] using flatTranslate hp hi hh t y ht)

theorem flatNoSym (hp : 5 ≤ p) (f : FlatMap p) (hf : spreadPattern (pattern f))
    (i : CubeKey K) (hi : flatStable f i) (hh : i.h = 0) (hz : i.a+i.b = 0) : i = cubeId K := by
  apply flatNoRow hp f hf i hi hh
  by_contra hn
  obtain ⟨z,x,y,hx,hy,ne⟩ := (hf _ (flatPerp hn)).2.2
  apply ne
  apply flatLine (fun t => pattern f t (z-t)) _ i.a x y hn hx hy
  · intro t ht
    rw [show z-(t+i.a) = z-t+i.b by rw [eq_neg_of_add_eq_zero_left hz]; abel]
    exact flatTranslate hp hi hh t _ ht
  · apply flatRightSize _ f.property.2 z
    rintro t ⟨r,hr⟩
    exact ⟨r,show t+(f.val (t,r)).1 = z by rw [hr,add_sub_cancel]⟩

theorem flatRowEq (hp : 5 ≤ p) (hf : spreadPattern (pattern f))
    (hi : flatStable f i) (hj : flatStable f j) (hh : i.h = j.h) (ha : i.a = j.a) : i = j := by
  apply cubeJoinLeft 0 (flatInv j)
  rw [flatInvJoin]
  apply flatNoRow hp f hf _ (flatStableJoin hp (flatStableInv hp hj) hi)
  · simpa only [cubeJoin,cubeId,hh] using congrArg CubeKey.h (flatInvJoin j)
  · simpa only [cubeJoin,cubeId,ha] using congrArg CubeKey.a (flatInvJoin j)

theorem flatColEq (hp : 5 ≤ p) (hf : spreadPattern (pattern f))
    (hi : flatStable f i) (hj : flatStable f j) (hh : i.h = j.h) (hb : i.b = j.b) : i = j := by
  apply cubeJoinLeft 0 (flatInv j)
  rw [flatInvJoin]
  apply flatNoCol hp f hf _ (flatStableJoin hp (flatStableInv hp hj) hi)
  · simpa only [cubeJoin,cubeId,hh] using congrArg CubeKey.h (flatInvJoin j)
  · simpa only [cubeJoin,cubeId,hb] using congrArg CubeKey.b (flatInvJoin j)

theorem flatSymEq (hp : 5 ≤ p) (hf : spreadPattern (pattern f))
    (hi : flatStable f i) (hj : flatStable f j) (hh : i.h = j.h)
    (hs : i.a+i.b = j.a+j.b) : i = j := by
  apply cubeJoinLeft 0 (flatInv j)
  rw [flatInvJoin]
  apply flatNoSym hp f hf _ (flatStableJoin hp (flatStableInv hp hj) hi)
  · simpa only [cubeJoin,cubeId,hh] using congrArg CubeKey.h (flatInvJoin j)
  · have ea := congrArg CubeKey.a (flatInvJoin j)
    have eb := congrArg CubeKey.b (flatInvJoin j)
    have hx := congrArg Prod.fst hs
    have hy := congrArg Prod.snd hs
    apply Prod.ext
    · have h1 := congrArg Prod.fst ea
      have h2 := congrArg Prod.fst eb
      simp [cubeJoin,cubeId,loc,skew] at hx hy h1 h2 ⊢
      linear_combination hx + (flatInv j).h * hy + h1 + h2
    · have h1 := congrArg Prod.snd ea
      have h2 := congrArg Prod.snd eb
      simp [cubeJoin,cubeId,loc,skew] at hy h1 h2 ⊢
      linear_combination hy + h1 + h2

end
end GraphMatroidUltimate
