import AffineShiftedStrip.KlConstants
import AffineShiftedStrip.BinarySums
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace AffineShiftedStrip.Kloosterman
open Finset


noncomputable section

variable {ι : Type} {S : ι → Type} [∀ i, CommRing (S i)]

def coordinateUnits : (∀ i, S i)ˣ ≃ (∀ i, (S i)ˣ) where
  toFun u i := ⟨(↑u : ∀ i, S i) i,(↑(u⁻¹) : ∀ i, S i) i,
    congrFun u.mul_inv i,congrFun u.inv_mul i⟩
  invFun v := ⟨fun i => ↑(v i),fun i => ↑((v i)⁻¹),
    funext fun i => (v i).mul_inv, funext fun i => (v i).inv_mul⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype ι]

def crtCharacter (ψ : ∀ i, AddChar (S i) ℂ) : AddChar (∀ i,S i) ℂ where
  toFun x := ∏ i, ψ i (x i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by intro x y; simp [AddChar.map_add_eq_mul,prod_mul_distrib]

def cost (d : ℕ) : ℝ :=
  (if d=1 then 2 else 1) * (if d=2 then 4 else 1) *
    (if d=3 then 125/64 else 1) * (if d=4 then 2 else 1) *
    (if d=5 then 1331/1024 else 1)

theorem costProduct (d p : ι → ℕ) (hi : Function.Injective p)
    (hp : ∀ i, p i ∈ Binary.primes (d i)) :
    (∏ i, cost (d i)) ≤ (globalCube:ℝ) := by
  have hb (n : ℕ) : #{i | d i = n} ≤ (Binary.primes n).length := by
    refine (card_le_card_of_injOn (t:=(Binary.primes n).toFinset) p ?_ hi.injOn).trans
      (List.toFinset_card_le _)
    intro i h
    exact List.mem_toFinset.mpr ((mem_filter.mp h).2 ▸ hp i)
  have h₁ := hb 1
  have h₂ := hb 2
  have h₃ := hb 3
  have h₄ := hb 4
  have h₅ := hb 5
  rw [Binary.fieldTwo.1] at h₁
  rw [Binary.fieldFour.1] at h₂
  rw [Binary.fieldEight.1] at h₃
  rw [Binary.fieldSixteen.1] at h₄
  rw [Binary.fieldThirtyTwo.1] at h₅
  simp only [cost,prod_mul_distrib,← prod_filter,prod_const,globalCube]
  push_cast
  gcongr <;> first | assumption | norm_num
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) h₂).trans_eq (pow_one _)

variable [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

theorem factorization (ψ : ∀ i, AddChar (S i) ℂ) (a b : ∀ i, S i) :
    kl (crtCharacter ψ) a b = ∏ i, kl (ψ i) (a i) (b i) := by
  unfold kl
  rw [Fintype.prod_sum]
  exact (Fintype.sum_equiv coordinateUnits _ _ fun _ => rfl)

theorem productMoment (C : ∀ i, Chain (S i)) (ψ : ∀ i, AddChar (S i) ℂ)
    (hψ : ∀ i, (ψ i).IsPrimitive) :
    (∑ a : (∀ i, S i), ∑ b : (∀ i, S i), ‖kl (crtCharacter ψ) a b‖^4) ≤
      (∏ i, (((C i).e+2).choose 2 : ℝ)) * (Fintype.card (∀ i, S i) : ℝ)^4 *
      ∏ i, ((C i).q : ℝ)^((C i).e/3) := by
  simp_rw [factorization]
  exact crtFourthMoment C ψ hψ

theorem productCube (ψ : ∀ i, AddChar (S i) ℂ) (a b : ∀ i,S i)
    (B g : ι → ℝ) (hu : ∀ i, 0 ≤ g i)
    (hc : (∏ i, B i) ≤ (globalCube : ℝ))
    (h : ∀ i, ‖kl (ψ i) (a i) (b i)‖^3 ≤ B i * (Fintype.card (S i) : ℝ)^2 * g i) :
    ‖kl (crtCharacter ψ) a b‖^3 ≤
      (globalCube : ℝ) * (Fintype.card (∀ i, S i) : ℝ)^2 * ∏ i, g i := by
  rw [factorization,norm_prod,← prod_pow]
  refine (prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => h i)).trans ?_
  rw [prod_mul_distrib,prod_mul_distrib,Fintype.card_pi,Nat.cast_prod,prod_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
    (prod_nonneg (fun i _ => hu i))

theorem binaryProduct (ψ : ∀ i, AddChar (S i) ℂ) (a b : ∀ i,S i)
    (d p : ι → ℕ) (hi : Function.Injective p) (hp : ∀ i, p i ∈ Binary.primes (d i))
    (g : ι → ℝ) (hu : ∀ i, 0 ≤ g i)
    (h : ∀ i, ‖kl (ψ i) (a i) (b i)‖^3 ≤
      cost (d i) * (Fintype.card (S i) : ℝ)^2 * g i) :
    ‖kl (crtCharacter ψ) a b‖^3 ≤
      (globalCube : ℝ) * (Fintype.card (∀ i, S i) : ℝ)^2 * ∏ i, g i :=
  productCube ψ a b (fun i => cost (d i)) g hu (costProduct d p hi hp) h

section Reduction
variable {R T : Type} [CommRing R] [CommRing T]

theorem equalFibres {G H : Type} [Group G] [Group H] [Fintype G] [DecidableEq H]
    (p : G →* H) (onto : Function.Surjective p) (y : H) :
    #{x : G | p x = y} = #{x : G | p x = 1} := by
  obtain ⟨v,rfl⟩ := onto y
  refine card_bij (fun u _ => u*v⁻¹) ?_ (fun _ _ _ _ he => mul_right_cancel he) ?_
  · intro u hu
    have h := (mem_filter.mp hu).2
    simp [h]
  · intro u hu
    have h := (mem_filter.mp hu).2
    exact ⟨u*v,by simp [h],by simp⟩

variable [Fintype R] [DecidableEq R] [DecidableEq T]

theorem liftFormula [Fintype T] (ψ : AddChar R ℂ) (χ : AddChar T ℂ) (a b : R) (a' b' : T)
    (p : R →+* T) (onto : Function.Surjective (Units.map p.toMonoidHom))
    (ha : ∀ z, ψ (a*z) = χ (a'*p z)) (hb : ∀ z, ψ (b*z) = χ (b'*p z)) :
    kl ψ a b = (#{x : Rˣ | Units.map p.toMonoidHom x = 1} : ℂ) * kl χ a' b' := by
  let g := Units.map p.toMonoidHom
  unfold kl
  rw [← sum_fiberwise univ g,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have ht (u : Rˣ) (hu : u ∈ univ.filter (fun z => g z = y)) :
      ψ (a*↑u + b*↑(u⁻¹)) = χ (a'*↑y+b'*↑(y⁻¹)) := by
    have hh := (mem_filter.mp hu).2
    rw [← hh,AddChar.map_add_eq_mul,ha,hb,AddChar.map_add_eq_mul];rfl
  rw [sum_congr rfl ht,sum_const,equalFibres g onto y,nsmul_eq_mul]

theorem liftCount (p : R →+* T) (d : ℕ) (hk : #{x : R | p x = 0} ≤ d) :
    #{x : Rˣ | Units.map p.toMonoidHom x = 1} ≤ d := by
  refine le_trans ?_ hk
  refine card_le_card_of_injOn (fun u : Rˣ => (↑u:R)-1) ?_ ?_
  · intro u hu
    have hh : p ↑u = 1 := congrArg Units.val (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_univ _,by rw [map_sub,map_one,hh,sub_self]⟩
  intro u _ v _ hv
  exact Units.ext (sub_left_inj.mp hv)

theorem liftedBound [Fintype T] (ψ : AddChar R ℂ) (χ : AddChar T ℂ) (a b : R) (a' b' : T)
    (p : R →+* T) (onto : Function.Surjective (Units.map p.toMonoidHom))
    (ha : ∀ z, ψ (a*z) = χ (a'*p z)) (hb : ∀ z, ψ (b*z) = χ (b'*p z))
    (d : ℕ) (hk : #{x : R | p x = 0} ≤ d) (hs : Fintype.card R = d * Fintype.card T)
    (B : ℝ) (hχ : ‖kl χ a' b'‖^3 ≤ B*(Fintype.card T : ℝ)^2) :
    ‖kl ψ a b‖^3 ≤ B*(Fintype.card R : ℝ)^2*d := by
  rw [liftFormula ψ χ a b a' b' p onto ha hb,norm_mul,Complex.norm_natCast,mul_pow,hs,
    Nat.cast_mul]
  have hc := liftCount p d hk
  have hc' : (#{x : Rˣ | Units.map p.toMonoidHom x = 1} : ℝ) ≤ d := by exact_mod_cast hc
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hc' 3) hχ (by positivity)
    (by positivity)).trans_eq (by ring)

end Reduction

def primeCap (f : ℕ) : ℝ :=
  if f ≤ 5 then Binary.Model.tabulated f else 2*Real.sqrt ((2:ℝ)^f)

theorem ratioCases (f : ℕ) (hf : 0 < f) :
    1 ≤ cost f ∧ ((2:ℝ)^Nat.gcd 2 f)^3 ≤ (cost f)^2 * (2:ℝ)^f ∧
    (primeCap f)^3 ≤ cost f * ((2:ℝ)^f)^2 := by
  by_cases h : f ≤ 5
  · interval_cases f <;> norm_num [cost,primeCap,Binary.Model.tabulated,Nat.gcd]
  have hi : (64:ℝ) ≤ 2 ^ f :=
    le_trans (by norm_num : (64:ℝ) ≤ 2^6) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hc : cost f = 1 := by
    simp [cost,show f≠1 by omega,show f≠2 by omega,show f≠3 by omega,
      show f≠4 by omega,show f≠5 by omega]
  obtain ⟨h₁,h₂⟩ := largeRatio (2^f) hi f
  simpa [hc,primeCap,h] using And.intro h₂ h₁

theorem primeFieldBound {d h : ℕ} (A : Binary.Model d h)
    [Fintype (Binary.QuotRing h)] [DecidableEq (Binary.QuotRing h)]
    (hd : d ≤ 5) (x y : Binary.QuotRing h) (hxy : x ≠ 0 ∨ y ≠ 0) :
    ‖kl A.addChar x y‖^3 ≤ cost d * (Fintype.card (Binary.QuotRing h) : ℝ)^2 := by
  have hb := (A.smallFieldMaximum hd).2 (show ‖kl A.addChar x y‖ ∈ A.values from ⟨x,y,hxy,rfl⟩)
  rw [A.size,Nat.cast_pow,Nat.cast_ofNat]
  have hg := (ratioCases d A.hd).2.2
  rw [primeCap,ite_eq_left hd] at hg
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 3).trans hg

section PrimePowers
variable {R : Type} [CommRing R] [Fintype R] [CharP R 2] [DecidableEq R]
variable {C : Chain R} (P : Uniformizer C)
variable {K : Type} [Field K] [Fintype K] [CharP K 2] [DecidableEq K]
variable (D : Residue P K)

theorem primePowerBound (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive)
    (θ : AddChar K ℂ) (hθ : θ.IsPrimitive) (htr : ∀ x : K, θ (x^2) = θ x)
    (f : ℕ) (hf : C.q = 2^f) (hf' : 0 < f) (a b : R) (hb : C.v b = 0)
    (c : K) (hc : c ≠ 0) (ht : ∀ z, ψ (P.π^(C.e-1)*z) = θ (c*D.red z))
    (hs : C.e = 1 → ‖kl ψ a b‖ ≤ primeCap f) :
    ‖kl ψ a b‖^3 ≤ cost f * (Fintype.card R:ℝ)^2 := by
  obtain ⟨h₁,h₂,h₃⟩ := ratioCases f hf'
  have hg : (C.q:ℝ) = (2:ℝ)^f := by exact_mod_cast hf
  rw [C.size,Nat.cast_pow,← pow_mul,mul_comm C.e 2]
  exact primitiveBound P D ψ hψ θ hθ htr f hf a b hb c hc ht (cost f) (primeCap f) h₁
    (by rwa [hg]) (by rwa [hg]) hs
end PrimePowers
end
end AffineShiftedStrip.Kloosterman
