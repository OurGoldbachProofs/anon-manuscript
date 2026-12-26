import CondensedCrown.EndLocalization
import CondensedCrown.EndFieldCenter
import CondensedCrown.EndIdeals

/-! Simplicity and center after extension to the local field. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCondensed.Light LiquidNullSequence CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt CondensedFrontier
open CondensedApex.Corona CondensedZenith.Endomorphism
namespace CondensedCrown.Corona
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
attribute [local instance] copies_limits copies_colimits power_add onto_epi
variable {p : ℕ}


variable [Fact p.Prime]

theorem compress_nonzero {x : Algebra p} (hx : x ≠ 0) :
    ∃ k : ℕ, ∃ a b, a * x * b = (p : Algebra p)^k := by
  classical
  have hex : ∃ k : ℕ, ¬ multipleAt (k+1) x := by
    by_contra! h
    apply hx
    apply separated
    rintro (_|n)
    · exact base_power x
    exact h n
  let k := Nat.find hex
  have hk : multipleAt k x := by
    cases h : k with
    | zero => exact base_power x
    | succ n =>
      by_contra hn
      have hl : k ≤ n := Nat.find_min' hex hn
      omega
  have hh : ¬ multipleAt (k+1) x := Nat.find_spec hex
  obtain ⟨y,hy⟩ := hk
  rw [hy] at hh ⊢
  obtain ⟨a,b,he⟩ := full y (fun hy => hh (raise_power hy))
  exact ⟨k,a,b,by rw [scalar_move,mul_assoc,he,mul_one]⟩

theorem compress_fractions {S : Type*} [Ring S] (e : Algebra p →+* S)
    (hu : IsUnit (p : S)) (hd : ∀ x, ∃ n : ℕ, ∃ a, e a = p^n • x)
    {x : S} (hx : x ≠ 0) : ∃ a b, a*x*b = 1 := by
  obtain ⟨n,y,hy⟩ := hd x
  rw [nsmul_eq_mul,Nat.cast_pow] at hy
  have h : y ≠ 0 := by
    intro he
    apply hx
    apply (hu.pow n).mul_left_cancel
    rw [← hy,he,map_zero,mul_zero]
  obtain ⟨k,a,b,he⟩ := compress_nonzero h
  have hg := congrArg e he
  rw [map_mul,map_mul,map_pow,map_natCast,hy,← mul_assoc] at hg
  obtain ⟨u,hu⟩ := hu.pow k
  refine ⟨↑u⁻¹ * (e a * (p : S)^n),e b,?_⟩
  rw [mul_assoc,mul_assoc,← mul_assoc _ x (e b),hg,← hu,Units.inv_mul]

lemma simple_compression {S : Type*} [Ring S] [Nontrivial S]
    (h : ∀ x : S, x ≠ 0 → ∃ a b, a*x*b = 1) : IsSimpleRing S := by
  have : Nontrivial (TwoSidedIdeal S) :=
    ⟨⊤,⊥,fun he => one_ne_zero ((TwoSidedIdeal.mem_bot S).mp
      (show (1 : S) ∈ (⊥ : TwoSidedIdeal S) by rw [← he]; exact TwoSidedIdeal.mem_top _))⟩
  refine ⟨⟨fun I => ?_⟩⟩
  by_cases he : ∀ x ∈ I, x = 0
  · left
    exact eq_bot_iff.mpr (TwoSidedIdeal.le_iff.mpr fun x hx =>
      (TwoSidedIdeal.mem_bot S).mpr (he x hx))
  right
  push Not at he
  obtain ⟨x,hx,hn⟩ := he
  obtain ⟨a,b,he⟩ := h x hn
  have h1 := I.mul_mem_right _ b (I.mul_mem_left a _ hx)
  rw [he] at h1
  exact eq_top_iff.mpr (TwoSidedIdeal.le_iff.mpr fun y _ => by
    change y ∈ I
    simpa only [one_mul] using I.mul_mem_right _ y h1)

theorem field_full {x : End (fieldTensor p)} (h : x ≠ 0) : ∃ a b, a*x*b = 1 := by
  obtain ⟨e,_,hu,hd⟩ := localized_end (p := p)
  exact compress_fractions e hu hd h

theorem field_simple (p : ℕ) [Fact p.Prime] : IsSimpleRing (End (fieldTensor p)) := by
  obtain ⟨e,hi,_,_⟩ := localized_end (p := p)
  have : Nontrivial (Algebra p) :=
    ⟨1,0,fun he => prime_proper p ⟨0,by rw [he,mul_zero]⟩⟩
  have := hi.nontrivial
  exact simple_compression fun _ => field_full

theorem field_center (p : ℕ) [Fact p.Prime] :
    Nonempty (Subring.center (End (fieldTensor p)) ≃+* ℚ_[p]) := by
  obtain ⟨e,hi,hu,hd⟩ := localized_end (p := p)
  exact identify_center e hu hd hi (center p)

end CondensedCrown.Corona
