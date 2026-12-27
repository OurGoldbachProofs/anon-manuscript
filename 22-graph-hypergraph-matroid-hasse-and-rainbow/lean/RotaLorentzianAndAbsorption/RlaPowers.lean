import RotaLorentzianAndAbsorption.RlaFractional
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RotaLorentzianAndAbsorption

variable {E : Type} [DecidableEq E] {k : ℕ}

def tally (U : Fin k → Finset E) (e : E) : ℕ :=
  ∑ i, if e ∈ U i then 1 else 0

-- This necessary half of symmetric discrete exchange only asks the first vector to move.
def unitExchange (P : (E → ℕ) → Prop) : Prop :=
  ∀ u v, P u → P v → ∀ e, v e < u e →
    ∃ f, u f < v f ∧ ∃ w, P w ∧
      ∀ z, w z + (if z = e then 1 else 0) = u z + (if z = f then 1 else 0)

theorem tallySum (U : Fin k → Finset E) (S : Finset E) :
    ∑ e ∈ S, tally U e = ∑ i, (S ∩ U i).card := by
  unfold tally
  rw [Finset.sum_comm]
  simp

theorem exchangeSum {u w : E → ℕ} {e f : E}
    (h : ∀ z, w z + (if z = e then 1 else 0) = u z + (if z = f then 1 else 0))
    (S : Finset E) :
    (∑ z ∈ S, w z) + (if e ∈ S then 1 else 0) =
    (∑ z ∈ S, u z) + (if f ∈ S then 1 else 0) := by
  have hh := Finset.sum_congr (s₁ := S) rfl (fun z _ => h z)
  simpa [Finset.sum_add_distrib] using hh

theorem tallyPos (U : Fin k → Finset E) (i : Fin k) (e : E) (he : e ∈ U i) :
    0 < tally U e := by
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨i,Finset.mem_univ _,by simp [he]⟩

variable {I : Type} [DecidableEq I] [Fintype I]
variable (M : RankMat (I × I))

def powerSupport (k : ℕ) (u : I × I → ℕ) : Prop :=
  ∃ U : Fin k → Finset (I × I), (∀ i, Common M Prod.fst (U i)) ∧ tally U = u

theorem rowTotal {u : I × I → ℕ} (hu : powerSupport M k u) (i : I) :
    ∑ z ∈ row i, u z = k := by
  obtain ⟨U,hU,rfl⟩ := hu
  rw [tallySum,← rowFibre]
  simp [fun j => (hU j).2.2 i]

theorem coverCell (hm : Square M) (e : I × I) :
    ∃ T, Common M Prod.fst T ∧ e ∈ T := by
  obtain ⟨w,_,hc,_,he⟩ := fractionalRota M hm (Fintype.card_pos_iff.mpr ⟨e.1⟩)
  by_contra! h
  have hz : ∑ T, w T * bit T e = 0 := by
    apply Finset.sum_eq_zero
    intro T _
    by_cases hw : w T = 0
    · rw [hw,zero_mul]
    simp [bit,h T (hc T hw)]
  exact zero_ne_one (hz.symm.trans (he e))

theorem commonUnique {T : Finset (I × I)} (hT : Common M Prod.fst T)
    {i x y : I} (hx : (i,x) ∈ T) (hy : (i,y) ∈ T) : x = y := by
  have h := hT.2.2 i
  rw [rowFibre] at h
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp h
  have hx' := Finset.mem_inter.mpr ⟨rowMem i x,hx⟩
  have hy' := Finset.mem_inter.mpr ⟨rowMem i y,hy⟩
  rw [he,Finset.mem_singleton] at hx' hy'
  exact congrArg Prod.snd (hx'.trans hy'.symm)

-- With an unused target entry, use a constant tuple that puts it in every copy.
theorem improvePower (hm : Square M) (hex : unitExchange (powerSupport M k))
    (b : I → I) (u : I × I → ℕ) (hu : powerSupport M k u)
    (i y : I) (hy : b i ≠ y) (hpos : 0 < u (i,y)) :
    ∃ w, powerSupport M k w ∧
      ∑ e ∈ cells b Finset.univ, u e < ∑ e ∈ cells b Finset.univ, w e := by
  obtain ⟨T,hT,he⟩ := coverCell M hm (i,b i)
  let V : Fin k → Finset (I × I) := fun _ => T
  have hv : powerSupport M k (tally V) := ⟨V,fun _ => hT,rfl⟩
  have hn : (i,y) ∉ T := fun h => hy (commonUnique M hT he h)
  have hv0 : tally V (i,y) = 0 := by simp [tally,V,hn]
  obtain ⟨⟨r,z⟩,hz,w,hw,hstep⟩ := hex _ _ hu hv (i,y) (hv0.trans_lt hpos)
  have hr := exchangeSum hstep (row i)
  rw [rowTotal M hw, rowTotal M hu] at hr
  have hrow : (r,z) ∈ row i := by
    by_contra h
    simp [h,rowMem] at hr
  rw [← rowFibre] at hrow
  have heq : r = i := (Finset.mem_filter.mp hrow).2
  subst r
  have hz' : (i,z) ∈ T := by
    by_contra h
    simp [tally,V,h] at hz
  have hb := commonUnique M hT he hz'
  have hs := exchangeSum hstep (cells b Finset.univ)
  subst z
  simp [cellsMem,hy] at hs
  exact ⟨w,hw,by omega⟩

theorem powerExchangeRigid (hm : Square M) (hk : 0 < k)
    (hex : unitExchange (powerSupport M k)) (b : I → I) : Good M b := by
  classical
  by_cases hn : Nonempty I
  · let i := Classical.choice hn
    obtain ⟨T,hT,_⟩ := coverCell M hm (i,i)
    let F := (Finset.univ : Finset (Fin k → Finset (I × I))).filter
      fun U => ∀ j, Common M Prod.fst (U j)
    have hmem : ∀ U, U ∈ F ↔ ∀ j, Common M Prod.fst (U j) := fun _ => by simp [F]
    obtain ⟨U,hU,hmax⟩ := Finset.exists_max_image F
      (fun U => ∑ e ∈ cells b Finset.univ, tally U e)
      ⟨fun _ => T,(hmem _).mpr (fun _ => hT)⟩
    let j : Fin k := ⟨0,hk⟩
    have ht := (hmem _).mp hU j
    have hsub : U j ⊆ cells b Finset.univ := by
      rintro ⟨r,y⟩ hy
      apply cellsMem.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      by_contra he
      obtain ⟨_,⟨W,hW,rfl⟩,hlt⟩ := improvePower M hm hex b (tally U)
        ⟨U,(hmem _).mp hU,rfl⟩ r y he (tallyPos U j _ hy)
      exact hlt.not_ge (hmax W ((hmem _).mpr hW))
    have hcard := ht.2.1.trans hm.1
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [cellsCard,Finset.card_univ,hcard])
    unfold Good
    rw [← heq,ht.1,hcard]
  have : IsEmpty I := not_nonempty_iff.mp hn
  have h := M.bound (cells b Finset.univ)
  rw [cellsCard,Finset.card_univ] at h
  unfold Good
  exact le_antisymm h (by simp)

theorem allPowersFail (hm : Square M) (hk : 0 < k) (b : I → I) (hb : ¬ Good M b) :
    ¬ unitExchange (powerSupport M k) :=
  fun hex => hb (powerExchangeRigid M hm hk hex b)

end RotaLorentzianAndAbsorption
