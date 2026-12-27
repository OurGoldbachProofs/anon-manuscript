import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbTotalAll
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbDegreeOne

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Tower
open Polynomial Multi
variable {K : Type*} [Field K] [CharZero K]

def disc : ℚ[X] := 4*X^5+X^4+4*X^3-30*X^2-24*X-31

theorem disc_ne : disc ≠ 0 := by
  intro h
  have a := congrArg (aeval (0:ℚ)) h
  norm_num [disc] at a

def Good (T x : K) :=
  x ≠ 0 ∧ x*(x-3)^2+4 ≠ 0 ∧ T*x*(x+T-3) ≠ 1 ∧
    ∀ b, Branch b → (x+b-3)*x*b ≠ 1 ∧ ∀ c, Branch c →
      x*b*c+1 ≠ 0 ∧ T*(x*b*c+1)+x+b+c-3 ≠ 0

theorem branches : {x : ℂ | Branch x}.Finite := by
  exact (Set.finite_singleton 1 |>.insert 5 |>.insert 7 |>.insert 13).subset
    (by intro x hx; rcases hx with rfl|rfl|rfl|rfl <;> simp)

theorem badFinite (T : ℂ) : {x : ℂ | ¬ Good T x}.Finite := by
  let F : ℂ[X] := X*(X-3)^2+4
  let G : ℂ[X] := C T*X*(X+C T-3)-1
  let H (b : ℂ) : ℂ[X] := (X+C b-3)*X*C b-1
  let I (b c : ℂ) : ℂ[X] := X*C b*C c+1
  let J (b c : ℂ) : ℂ[X] := C T*(X*C b*C c+1)+X+C b+C c-3
  have nf : F ≠ 0 := by intro h; have := congrArg (eval 0) h; norm_num [F] at this
  have ng : G ≠ 0 := by intro h; have := congrArg (eval 0) h; norm_num [G] at this
  have nh (b) : H b ≠ 0 := by intro h; have := congrArg (eval 0) h; norm_num [H] at this
  have ni (b c) : I b c ≠ 0 := by intro h; have := congrArg (eval 0) h; norm_num [I] at this
  have nj {b c} (hb : Branch b) (hc : Branch c) : J b c ≠ 0 := by
    intro h
    have e := congrArg (eval 0) h
    have d := congrArg (eval 1) h
    norm_num [J] at e d
    exact Multi.two hb hc (T:=T) (by linear_combination d-e) e
  have r : (⋃ b ∈ {x : ℂ | Branch x}, ({x | (H b).IsRoot x} ∪
      ⋃ c ∈ {x : ℂ | Branch x}, ({x | (I b c).IsRoot x} ∪ {x | (J b c).IsRoot x}))).Finite :=
    branches.biUnion fun b hb => (finite_setOfPred_isRoot (nh b)).union (branches.biUnion
      fun c hc => (finite_setOfPred_isRoot (ni b c)).union (finite_setOfPred_isRoot (nj hb hc)))
  apply (((finite_setOfPred_isRoot nf).union ((finite_setOfPred_isRoot ng).union r)).insert 0).subset
  intro x
  simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_union,Set.mem_iUnion,IsRoot.def,
    F,G,H,I,J,eval_add,eval_sub,eval_mul,eval_pow,eval_ofNat,eval_one,eval_X,eval_C,
    sub_eq_zero,Good]
  push Not
  intro h
  by_cases a : x=0
  · exact .inl a
  right
  by_cases b : x*(x-3)^2+4=0
  · exact .inl b
  right
  by_cases c : T*x*(x+T-3)=1
  · exact .inl c
  obtain ⟨y,d,e⟩ := h a b c
  refine .inr ⟨y,d,?_⟩
  by_cases j : (x+y-3)*x*y=1
  · exact .inl j
  obtain ⟨z,f,g⟩ := e j
  refine .inr ⟨z,f,?_⟩
  by_cases r : x*y*z+1=0
  · exact .inl r
  exact .inr (sub_eq_zero.mp (g r))

variable {ℓ : ℕ} [Fact ℓ.Prime] (D : Family.Data ℓ) (L : List ℕ)

def values : Set ℂ := insert 0 ((fun u : ℂ => (scale D L:ℂ)*aeval u (P D L)) ''
  (derivative (P D L)).rootSet ℂ)

def Chosen (n : ℕ) := n ≠ 0 ∧ ∀ t x : ℂ, aeval t disc=0 → (x-1)*t=(x+1)*n →
    ∀ T ∈ values D L, Good T x

theorem select : ∃ n, Chosen D L n := by
  have v : (values D L).Finite := ((rootSet_finite ..).image _).insert _
  have s : (⋃ T ∈ values D L, {x : ℂ | ¬Good T x}).Finite := v.biUnion fun T _ => badFinite T
  let f (a : ℂ × ℂ) := (a.2-1)*a.1/(a.2+1)
  have b := (((rootSet_finite disc ℂ).prod s).image f).preimage
    (f := (Nat.cast : ℕ → ℂ)) Nat.cast_injective.injOn
  obtain ⟨n,h⟩ := (b.insert 0).exists_notMem
  refine ⟨n,fun z => h (.inl z),?_⟩
  intro t x e k T m; by_contra q
  have xp : x+1 ≠ 0 := by
    intro hz
    rw [hz,zero_mul,add_eq_zero_iff_eq_neg.mp hz] at k
    have h0 : t=0 := by linear_combination -k/2
    norm_num [h0,disc,map_ofNat] at e
  exact h (.inr ⟨(t,x),⟨(mem_rootSet_of_ne disc_ne).mpr e,
    Set.mem_iUnion₂.mpr ⟨T,m,q⟩⟩,div_eq_iff xp |>.mpr (k.trans (mul_comm ..))⟩)

def shift : ℕ := (select D L).choose
theorem shift_ne : shift D L ≠ 0 := (select D L).choose_spec.1

def extra (x : K) := ∃ t : K, aeval t disc=0 ∧ (x-1)*t=(x+1)*shift D L

theorem pullGood {F : Type*} [Field F] [CharZero F] (φ : K →ₐ[ℚ] F) {T x : K}
    (h : Good (φ T) (φ x)) : Good T x := by
  refine ⟨fun e => h.1 (by rw [e,map_zero]),fun e => h.2.1 ?_,fun e => h.2.2.1 ?_,?_⟩
  · simpa [map_ofNat] using congrArg φ e
  · simpa [map_ofNat] using congrArg φ e
  intro b hb
  have bh {z : K} (a : Branch z) : Branch (φ z) := by
    rcases a with rfl|rfl|rfl|rfl <;> simp [Branch,map_ofNat]
  obtain ⟨m,n⟩ := h.2.2.2 _ (bh hb)
  refine ⟨fun e => m ?_,?_⟩
  · simpa [map_ofNat] using congrArg φ e
  intro c hc
  obtain ⟨p,q⟩ := n _ (bh hc)
  exact ⟨fun e => p (by simpa using congrArg φ e),fun e => q (by simpa [map_ofNat] using congrArg φ e)⟩

theorem good {x T : K} (a : extra D L x)
    (v : T=0 ∨ ∃ u : K, aeval u (derivative (P D L))=0 ∧ T=(scale D L:K)*aeval u (P D L)) :
    Good T x := by
  obtain ⟨t,e,z⟩ := a
  let E := algebraicClosure ℚ K
  let φ : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let ψ : E →ₐ[ℚ] K := E.val
  let l : E := ⟨t,mem_algebraicClosure_iff.mpr ⟨disc,disc_ne,e⟩⟩
  have n : t-(shift D L:K) ≠ 0 := by
    intro h
    have v : (shift D L:K) ≠ 0 := by exact_mod_cast shift_ne D L
    exact v (by linear_combination ((x-1)*h-z)/2)
  let y : E := (l+shift D L)/(l-shift D L)
  have ey : ψ y=x := by
    simp only [y,map_add,map_sub,map_div₀,map_natCast,show ψ l=t by rfl]
    rw [div_eq_iff n]
    linear_combination -z
  have lt : aeval l disc=0 := by
    apply ψ.injective
    change ψ (aeval l disc)=ψ 0
    rw [map_zero,← aeval_algHom_apply ψ,show ψ l=t by rfl,e]
  have eq : (y-1)*l=(y+1)*shift D L := by
    refine ψ.injective ?_
    change ψ ((y-1)*l)=ψ ((y+1)*shift D L)
    simpa only [map_add,map_sub,map_mul,map_one,map_natCast,ey,show ψ l=t by rfl] using z
  have aux (s : E) (o : φ s ∈ values D L) : Good (ψ s) x := by
    rw [← ey]
    have h := (select D L).choose_spec.2 (φ l) (φ y) (by rw [aeval_algHom_apply,lt,map_zero])
      (by simpa [shift] using congrArg φ eq) _ o
    have j := pullGood φ h
    have Y : Good (ψ s) (ψ y) := by
      have nz {r : E} (hr : r ≠ 0) : ψ r ≠ 0 := by simpa using ψ.injective.ne hr
      have lift {b : K} (hb : Branch b) : ∃ d : E, Branch d ∧ ψ d=b := by
        rcases hb with rfl|rfl|rfl|rfl
        · exact ⟨1,.inl rfl,map_one _⟩
        · exact ⟨5,.inr (.inl rfl),map_ofNat _ _⟩
        · exact ⟨7,.inr (.inr (.inl rfl)),map_ofNat _ _⟩
        · exact ⟨13,.inr (.inr (.inr rfl)),map_ofNat _ _⟩
      refine ⟨nz j.1,by simpa [map_ofNat] using nz j.2.1,?_,?_⟩
      · simpa [map_ofNat] using (ψ.injective.ne j.2.2.1)
      intro b hb
      obtain ⟨i,hi,rfl⟩ := lift hb
      obtain ⟨p,q⟩ := j.2.2.2 _ hi
      refine ⟨by simpa [map_ofNat] using ψ.injective.ne p,?_⟩
      intro c hc
      obtain ⟨k,hk,rfl⟩ := lift hc
      exact ⟨by simpa using nz (q _ hk).1,by simpa [map_ofNat] using nz (q _ hk).2⟩
    exact Y
  rcases v with rfl|⟨u,d,rfl⟩
  · simpa using aux 0 (by simp [values])
  let U : E := ⟨u,mem_algebraicClosure_iff.mpr ⟨_,nonconstant D L,d⟩⟩
  have H : aeval U (derivative (P D L))=0 := by
    apply ψ.injective
    change ψ (aeval U (derivative (P D L)))=ψ 0
    rw [map_zero,← aeval_algHom_apply ψ,show ψ U=u by rfl,d]
  have J := aux ((scale D L:E)*aeval U (P D L)) (Set.mem_insert_of_mem _
    ⟨φ U,(mem_rootSet_of_ne (nonconstant D L)).mpr (by rw [aeval_algHom_apply,H,map_zero]),
      by simp [aeval_algHom_apply]⟩)
  rwa [map_mul,map_natCast,← aeval_algHom_apply,show ψ U=u by rfl] at J
end Tower
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
