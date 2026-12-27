import RotaLorentzianAndAbsorption.RlaPerturb

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RotaLorentzianAndAbsorption

variable {E : Type} [DecidableEq E] [Fintype E] (M : RankMat E)
variable {J : Type} [DecidableEq J] (f : E → J)

def bit (T : Finset E) (e : E) : ℚ := if e ∈ T then 1 else 0

def Common (T : Finset E) : Prop :=
  M.r T = T.card ∧ T.card = M.r Finset.univ ∧ ∀ j, (fibre f j ∩ T).card = 1

def Mix (x : E → ℚ) : Prop :=
  ∃ w : Finset E → ℚ, (∀ T, 0 ≤ w T) ∧ (∀ T, w T ≠ 0 → Common M f T) ∧
    ∑ T, w T = 1 ∧ ∀ e, ∑ T, w T * bit T e = x e

omit [Fintype E] in
theorem bitCount (T S : Finset E) :
    (∑ e ∈ S, bit T e) = ((S ∩ T).card : ℚ) := by
  simp [bit]

theorem bitCommon (T : Finset E) (h : Feasible M f (bit T)) : Common M f T := by
  have ht := h.1.1
  unfold Tight at ht
  rw [bitCount,Finset.univ_inter] at ht
  have hcard : T.card = M.r Finset.univ := by exact_mod_cast ht
  have hi := h.1.2 T
  rw [bitCount,Finset.inter_self] at hi
  refine ⟨le_antisymm (M.bound T) (by exact_mod_cast hi), hcard,fun j => ?_⟩
  have hr := h.2 j
  rw [bitCount] at hr
  exact_mod_cast hr

theorem pureMix (x : E → ℚ) (hx : Feasible M f x) (h : ¬ (parts x).Nonempty) :
    Mix M f x := by
  let T := Finset.univ.filter fun e => x e = 1
  have he : x = bit T := by
    funext e
    obtain ⟨a,ha⟩ := show Whole (x e) from
      not_not.mp fun hn => h ⟨e,(partMem x e).mpr hn⟩
    obtain ⟨hl,hu⟩ := unitBounds M hx.1 e
    rw [← ha] at hl hu
    have hl' : 0 ≤ a := by exact_mod_cast hl
    have hu' : a ≤ 1 := by exact_mod_cast hu
    have : x e = 0 ∨ x e = 1 := by
      rcases show a = 0 ∨ a = 1 by omega with h₀ | h₁
      · left; rw [← ha,h₀]; simp
      right; rw [← ha,h₁]; simp
    rcases this with he | he <;> simp [bit,T,he]
  rw [he] at hx ⊢
  refine ⟨fun S => if S = T then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro S; by_cases hs : S = T <;> simp [hs]
  · intro S hs
    by_cases hst : S = T
    · exact hst.symm ▸ bitCommon M f T hx
    simp [hst] at hs
  · simp
  intro e
  simp [ite_mul]

theorem mixBlend {x y : E → ℚ} (hx : Mix M f x) (hy : Mix M f y)
    (p q : ℚ) (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : p+q=1) :
    Mix M f (fun e => p * x e + q * y e) := by
  obtain ⟨u,hu,hcu,hsu,heu⟩ := hx
  obtain ⟨v,hv,hcv,hsv,hev⟩ := hy
  refine ⟨fun T => p*u T + q*v T, fun T =>
    add_nonneg (mul_nonneg hp (hu T)) (mul_nonneg hq (hv T)), ?_, ?_, ?_⟩
  · intro T hT
    by_contra h
    exact hT (by simp [not_not.mp (mt (hcu T) h),not_not.mp (mt (hcv T) h)])
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hsu,hsv,mul_one,mul_one,ht]
  intro e
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,heu,hev]

theorem splitMix {x d : E → ℚ} {u v : ℚ} (hu : 0 < u) (hv : 0 < v)
    (ha : Mix M f (shift x d u)) (hb : Mix M f (shift x (-d) v)) : Mix M f x := by
  have h := add_pos hu hv
  have hmix := mixBlend M f ha hb (v/(u+v)) (u/(u+v)) (div_nonneg hv.le h.le)
    (div_nonneg hu.le h.le) (by rw [← add_div,add_comm v u,div_self h.ne'])
  have he : (fun e => v/(u+v)*shift x d u e + u/(u+v)*shift x (-d) v e) = x := by
    funext e
    simp only [shift,Pi.neg_apply]
    field_simp
    ring
  rwa [he] at hmix

-- Rational decomposition of the intersection with any unit partition constraints.
theorem intersectionMix (x : E → ℚ) (hx : Feasible M f x) : Mix M f x := by
  suffices H : ∀ S : Finset (Finset E), ∀ y : E → ℚ, Feasible M f y →
      loose M y = S → Mix M f y from H _ x hx rfl
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro y hy he
    by_cases hn : (parts y).Nonempty
    · obtain ⟨d,hd⟩ := directionExists M f hy hn
      obtain ⟨u,hu,ha,hsa⟩ := hitBoundary M f hy hd
      obtain ⟨v,hv,hb,hsb⟩ := hitBoundary M f hy (reverseDir M f hd)
      rw [he] at hsa hsb
      exact splitMix M f hu hv (ih _ hsa _ ha rfl) (ih _ hsb _ hb rfl)
    exact pureMix M f y hy hn

end RotaLorentzianAndAbsorption
