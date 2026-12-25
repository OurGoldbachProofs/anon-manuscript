import AffineShiftedStrip.KlLifting
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace AffineShiftedStrip.Kloosterman
open Finset


noncomputable section
open scoped Classical

theorem quarticInv {R : Type} [CommRing R] (u : Rˣ) (d : R) (hd : d^4 = 0) :
    (↑u + d) * (↑(u⁻¹) - d*(↑(u⁻¹):R)^2 + d^2*(↑(u⁻¹):R)^3 - d^3*(↑(u⁻¹):R)^4) = 1 := by
  linear_combination (1-d*↑(u⁻¹)+d^2*(↑(u⁻¹):R)^2-d^3*(↑(u⁻¹):R)^3) * u.mul_inv -
    (↑(u⁻¹):R)^4 * hd

def translate {R : Type} [CommRing R] (u : Rˣ) (d : R) (hd : d^4 = 0) :=
  Units.mkOfMulEqOne _ _ (quarticInv u d hd)

variable {R : Type} [CommRing R] [Fintype R] {C : Chain R} (P : Uniformizer C)
include P in
theorem unitDistance (u v : Rˣ) :
    C.v ((↑(u⁻¹):R) - ↑(v⁻¹)) = C.v ((v:R) - ↑u) := by
  have h : (↑(u⁻¹):R)-↑(v⁻¹) = (↑v-↑u)*(↑(u⁻¹)*↑(v⁻¹):R) := by
    linear_combination (↑(v⁻¹):R)*u.mul_inv - (↑(u⁻¹):R)*v.mul_inv
  have ht : C.v ((↑v:R)-↑u) ≤ C.e := by
    simpa using (C.mul ((↑v:R)-↑u) 1).trans_le (min_le_left _ _)
  rw [h,C.mul,C.mul,(P.unit _).mpr (u⁻¹).isUnit,(P.unit _).mpr (v⁻¹).isUnit]
  omega

theorem phaseStable [CharP R 2] (ψ : AddChar R ℂ) (r : ℕ) (he : C.e = 3*r+1) (a b x y : R)
    (hx : survives P ψ a b x (r+1)) (hd : r ≤ C.v (x-y)) :
    survives P ψ a b y (r+1) := by
  intro z
  let t := P.π^(r+1)*z
  have ht : r+1 ≤ C.v t := by unfold t;rw [C.mul,uniformizerPower];omega
  have h₂ : (x-y)^2*t = 0 := (P.detects _).mp (by rw [sq,C.mul,C.mul];omega)
  have h₃ : (x-y)*t^2 = 0 := (P.detects _).mp (by rw [sq,C.mul,C.mul];omega)
  have h : phase a b y t = phase a b x t := by
    unfold phase
    linear_combination b*h₂ - b*(x^2+x*y+y^2)*h₃ +
      (b*y*(x-y)*t) * (CharTwo.two_eq_zero (R:=R))
  change ψ (phase a b y t) = 1
  rw [h]
  exact hx z

theorem criticalClass [CharP R 2] [DecidableEq R] (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive)
    (r : ℕ) (he : C.e = 3*r+1) (a b : R) (hb : C.v b = 0) (v : Rˣ)
    (hv : v ∈ active P ψ a b (r+1)) (u : Rˣ) :
    u ∈ active P ψ a b (r+1) ↔ r ≤ C.v ((↑u:R)-↑v) := by
  simp only [active,mem_filter,mem_univ,true_and] at hv ⊢
  rw [← unitDistance P v u]
  refine ⟨fun hu => ?_,phaseStable P ψ r he a b _ _ hv⟩
  have := classCongruence P ψ hψ a b _ _ hb (r+1) (by omega) hv hu
  omega

variable {K : Type} [Field K] [Fintype K]

/-- Residue representatives together with the principal ideal property. -/
structure Residue (P : Uniformizer C) (K : Type) [Field K] [Fintype K] where
  red : R →+* K
  rep : K → R
  size : Fintype.card K = C.q
  sectionRep : ∀ z, red (rep z) = z
  kernel : ∀ x, red x = 0 ↔ 1 ≤ C.v x
  divides : ∀ n x, n ≤ C.v x → ∃ y, x = P.π^n*y
  triangle : ∀ x y, min (C.v x) (C.v y) ≤ C.v (x-y)

variable (D : Residue P K)
include D

theorem phaseDescends [CharP R 2] (ψ : AddChar R ℂ) (a b x : R) (r : ℕ)
    (hs : survives P ψ a b x (r+1)) :
    ∃ χ : AddChar K ℂ, ∀ y, ψ (phase a b x (P.π^r*y)) = χ (D.red y) := by
  let f := fun y => ψ (phase a b x (P.π^r*y))
  have hf (y z : R) : f (y+z) = f y * f z := by
    unfold f
    rw [mul_add,phaseAdd,AddChar.map_add_eq_mul]
  have lift (y z : R) (h : D.red y = D.red z) : f y = f z := by
    obtain ⟨w,hw⟩ := D.divides 1 (y-z) ((D.kernel _).mp (by rw [map_sub,h,sub_self]))
    have h' : f (y-z) = 1 := by
      unfold f
      rw [hw,← mul_assoc,← pow_add]
      exact hs w
    rw [← sub_add_cancel y z,hf,h',one_mul]
  let χ : AddChar K ℂ := {
    toFun := fun t => f (D.rep t)
    map_zero_eq_one' := by
      rw [lift (D.rep 0) 0 (by rw [D.sectionRep,map_zero])]
      simp [f,phase]
    map_add_eq_mul' := fun u v => by
      rw [← hf]
      apply lift
      rw [map_add,D.sectionRep,D.sectionRep,D.sectionRep] }
  exact ⟨χ,fun y => lift _ _ (D.sectionRep _).symm⟩

def digit (r : ℕ) (i : K × R) := P.π^r * D.rep i.1 + i.2

def digits (r : ℕ) : Finset (K × R) :=
  (univ : Finset K) ×ˢ ({z : R | r+1 ≤ C.v z} : Finset R)

theorem digitVal [CharP R 2] (r : ℕ) (he : C.e = 3*r+1) (i : K × R)
    (hi : i ∈ digits (C:=C) r) : r ≤ C.v (digit P D r i) := by
  have h₂ := (mem_filter.mp (mem_product.mp hi).2).2
  unfold digit
  rw [← CharTwo.sub_eq_add]
  refine le_trans ?_ (D.triangle _ _)
  rw [C.mul,uniformizerPower]
  omega

theorem digitInjective (r : ℕ) (_he : C.e = 3*r+1) :
    Set.InjOn (digit P D r) ↑(digits (K:=K) (C:=C) r) := by
  rintro ⟨i,z⟩ hi ⟨j,w⟩ hj h
  simp only [mem_coe,digits,mem_product,mem_filter,mem_univ,true_and] at hi hj
  change P.π^r * D.rep i + z = P.π^r * D.rep j + w at h
  have hd : w-z = P.π^r*(D.rep i-D.rep j) := by linear_combination -h
  have ht := D.triangle w z
  rw [hd,C.mul,uniformizerPower] at ht
  have h₁ : D.red (D.rep i-D.rep j) = 0 := (D.kernel _).mpr (by omega)
  rw [map_sub,D.sectionRep,D.sectionRep,sub_eq_zero] at h₁
  subst j
  rw [add_left_cancel h]

theorem digitSurjective (r : ℕ) (he : C.e = 3*r+1) (d : R) (hd : r ≤ C.v d) :
    ∃ i ∈ digits (C:=C) r, digit P D r i = d := by
  obtain ⟨t,rfl⟩ := D.divides r d hd
  refine ⟨(D.red t,P.π^r*(t-D.rep (D.red t))),?_,?_⟩
  · refine mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    have h := (D.kernel (t-D.rep (D.red t))).mp (by rw [map_sub,D.sectionRep,sub_self])
    dsimp only
    rw [C.mul,uniformizerPower]
    omega
  · simp only [digit]
    ring

theorem digitQuartic [CharP R 2] (r : ℕ) (hr : 0 < r) (he : C.e = 3*r+1)
    (i : K × R) (hi : i ∈ digits (C:=C) r) : (digit P D r i)^4 = 0 := by
  have hv := digitVal P D r he i hi
  rw [← P.detects,show 4 = 2+2 by rfl,pow_add,sq,C.mul,C.mul]
  omega

theorem digitValue [CharP R 2] (ψ : AddChar R ℂ) (θ χ : AddChar K ℂ)
    (r : ℕ) (hr : 0 < r) (he : C.e = 3*r+1) (a b : R) (v : Rˣ) (c : K)
    (ht : ∀ z, ψ (P.π^(3*r)*z) = θ (c*D.red z))
    (hχ : ∀ y, ψ (phase a b ↑(v⁻¹) (P.π^r*y)) = χ (D.red y))
    (i : K × R) (hi : i ∈ digits (C:=C) r) :
    let u := translate v _ (digitQuartic P D r hr he i hi)
    ψ (a*↑u+b*↑(u⁻¹)) = ψ (a*↑v+b*↑(v⁻¹)) *
      (θ ((c*D.red (b*(↑(v⁻¹):R)^4))*i.1^3) * χ i.1) := by
  let d := digit P D r i
  have h₂ := (mem_filter.mp (mem_product.mp hi).2).2
  obtain ⟨w,hw⟩ := D.divides (r+1) i.2 h₂
  let y := D.rep i.1 + P.π*w
  have hy : d = P.π^r*y := by
    unfold d digit y
    rw [hw,pow_succ,mul_add,mul_assoc]
  have hred : D.red y = i.1 := by
    have hz := (D.kernel P.π).mpr P.val.ge
    unfold y
    rw [map_add,D.sectionRep,map_mul,hz,zero_mul,add_zero]
  change ψ (a*(↑v+d) + b*(↑(v⁻¹) - d*(↑(v⁻¹):R)^2 + d^2*(↑(v⁻¹):R)^3 - d^3*(↑(v⁻¹):R)^4)) = _
  rw [show a*(↑v+d) + b*(↑(v⁻¹) - d*(↑(v⁻¹):R)^2 + d^2*(↑(v⁻¹):R)^3 - d^3*(↑(v⁻¹):R)^4) =
    a*↑v+b*↑(v⁻¹) + (-(d^3*(b*↑(v⁻¹)^4)) + phase a b ↑(v⁻¹) d) by unfold phase;ring,
    CharTwo.neg_eq,hy,mul_pow,← pow_mul,mul_comm r 3,mul_assoc (P.π^(3*r)),
    AddChar.map_add_eq_mul,AddChar.map_add_eq_mul ψ (P.π^(3*r)*_),ht,hχ,
    map_mul D.red (y^3),map_pow D.red y,hred]
  congr 3
  ring

variable [CharP R 2] [DecidableEq R]

theorem criticalSum (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive)
    (θ : AddChar K ℂ) (r : ℕ) (hr : 0 < r) (he : C.e = 3*r+1)
    (a b : R) (hb : C.v b = 0) (c : K) (hc : c ≠ 0)
    (ht : ∀ z, ψ (P.π^(3*r)*z) = θ (c*D.red z)) (v : Rˣ)
    (hv : v ∈ active P ψ a b (r+1)) :
    ∃ A : K, A ≠ 0 ∧ ∃ χ : AddChar K ℂ,
      kl ψ a b = ψ (a*↑v+b*↑(v⁻¹)) * C.q^(2*r) * ∑ i, θ (A*i^3) * χ i := by
  obtain ⟨χ,hχ⟩ := phaseDescends P D ψ a b ↑(v⁻¹) r (mem_filter.mp hv).2
  let A := c*D.red (b*(↑(v⁻¹):R)^4)
  have hA : A ≠ 0 := by
    have hu : IsUnit (b*(↑(v⁻¹):R)^4) := ((P.unit _).mp hb).mul ((v⁻¹).isUnit.pow 4)
    exact mul_ne_zero hc (hu.map D.red).ne_zero
  refine ⟨A,hA,χ,?_⟩
  let g := fun i : K × R => ψ (a*↑v+b*↑(v⁻¹)) * (θ (A*i.1^3) * χ i.1)
  rw [localized P ψ a b (r+1) (by omega)]
  calc
    _ = ∑ i ∈ digits (C:=C) r, g i := by
      symm
      refine sum_bij (fun i hi => translate v _ (digitQuartic P D r hr he i hi))
        ?_ ?_ ?_ (fun i hi => (digitValue P D ψ θ χ r hr he a b v c ht hχ i hi).symm)
      · intro i hi
        rw [criticalClass P ψ hψ r he a b hb v hv]
        change r ≤ C.v ((v:R)+digit P D r i - ↑v)
        rw [add_sub_cancel_left]
        exact digitVal P D r he i hi
      · intro i hi j hj hij
        have h : (v:R) + digit P D r i = ↑v + digit P D r j := congrArg Units.val hij
        exact digitInjective P D r he hi hj (add_left_cancel h)
      · intro u hu
        obtain ⟨i,hi,h⟩ := digitSurjective P D r he ((u:R)-↑v)
          ((criticalClass P ψ hψ r he a b hb v hv u).mp hu)
        refine ⟨i,hi,Units.ext ?_⟩
        change (v:R)+digit P D r i = ↑u
        rw [h,add_sub_cancel]
    _ = _ := by
      rw [digits,sum_product]
      simp only [g,sum_const,C.count (r+1) (by omega),nsmul_eq_mul,Nat.cast_pow,
        show C.e-(r+1) = 2*r by omega,← mul_sum]
      ring

theorem criticalBound [CharP K 2] [DecidableEq K]
    (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) (θ : AddChar K ℂ)
    (hθ : θ.IsPrimitive) (htr : ∀ x : K, θ (x^2) = θ x)
    (f : ℕ) (hf : C.q = 2^f) (r : ℕ) (hr : 0 < r) (he : C.e = 3*r+1)
    (a b : R) (hb : C.v b = 0) (c : K) (hc : c ≠ 0)
    (ht : ∀ z, ψ (P.π^(3*r)*z) = θ (c*D.red z)) :
    ‖kl ψ a b‖ ≤ (C.q : ℝ)^(2*r) * Real.sqrt (C.q * (2:ℝ)^(Nat.gcd 2 f)) := by
  by_cases h : (active P ψ a b (r+1)).Nonempty
  · obtain ⟨v,hv⟩ := h
    obtain ⟨A,hA,χ,hχ⟩ := criticalSum P D ψ hψ θ r hr he a b hb c hc ht v hv
    rw [hχ,norm_mul,norm_mul,AddChar.norm_apply,one_mul,norm_pow,Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hg := cubicGauss θ χ hθ htr A hA f (D.size.trans hf)
    rwa [D.size] at hg
  rw [localized P ψ a b (r+1) (by omega),not_nonempty_iff_eq_empty.mp h,sum_empty,norm_zero]
  positivity

end
end AffineShiftedStrip.Kloosterman
