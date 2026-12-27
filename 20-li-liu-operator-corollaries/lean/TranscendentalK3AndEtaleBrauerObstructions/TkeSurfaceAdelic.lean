import TranscendentalK3AndEtaleBrauerObstructions.TkeSurfaceGlobal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Surface


variable {p : ℕ} [Fact p.Prime]

theorem projective {M : ℕ} {u v x y z : ℚ_[p]} (h : On (M:ℚ_[p]) u v x y z)
    (nz : Nonzero u v x y z) :
    ∃ (c : ℚ_[p]) (a b d e f : ℤ_[p]), c ≠ 0 ∧
      ↑a = c*u ∧ ↑b = c*v ∧ ↑d = c*x ∧ ↑e = c*y ∧ ↑f = c*z ∧
      On (M:ℤ_[p]) a b d e f ∧ Primitive a b d e f := by
  classical
  let S : Finset ℚ_[p] := {u,v,x,y,z}
  obtain ⟨r,hr,mx⟩ := S.exists_max_image (fun a => ‖a‖) ⟨u,by simp [S]⟩
  have nr : r ≠ 0 := by
    intro t
    have g (a : ℚ_[p]) (ha : a ∈ S) : a = 0 := by
      have l := mx a ha
      simpa [t] using l
    exact nz ⟨g _ (by simp [S]),g _ (by simp [S]),g _ (by simp [S]),g _ (by simp [S]),
      g _ (by simp [S])⟩
  let F (a : ℚ_[p]) (ha : a ∈ S) : ℤ_[p] :=
    ⟨r⁻¹*a,by change ‖r⁻¹ * a‖ ≤ 1
              rw [norm_mul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr nr),mul_one]
              exact mx _ ha⟩
  refine ⟨r⁻¹,F u (by simp [S]),F v (by simp [S]),F x (by simp [S]),F y (by simp [S]),
    F z (by simp [S]),inv_ne_zero nr,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · have g := h.scale r⁻¹
    constructor
    · apply PadicInt.ext
      push_cast
      exact g.1
    · apply PadicInt.ext
      push_cast
      exact g.2
  · have uni (a : ℚ_[p]) (ha : a ∈ S) (e : a = r) : PadicInt.toZMod (F a ha) ≠ 0 := by
      intro t
      apply Ternary.mod_zero.mp t
      rw [PadicInt.isUnit_iff,← PadicInt.norm_coe]
      change ‖r⁻¹ * a‖ = 1
      rw [e,inv_mul_cancel₀ nr,norm_one]
    rintro ⟨a,b,d,e,f⟩
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with t|t|t|t|t
    · exact uni u (by simp [S]) t.symm a
    · exact uni v (by simp [S]) t.symm b
    · exact uni x (by simp [S]) t.symm d
    · exact uni y (by simp [S]) t.symm e
    · exact uni z (by simp [S]) t.symm f

theorem padic_place {L : List ℕ} (h : Factors L) (p : ℕ) [Fact p.Prime] :
    Soluble (L.prod : ℚ_[p]) := by
  obtain ⟨u,v,x,y,z,e,nz⟩ := everywhere h p
  refine ⟨u,v,x,y,z,?_,?_⟩
  · simpa only [map_natCast,PadicInt.algebraMap_apply] using e.map (algebraMap ℤ_[p] ℚ_[p])
  · simpa [Nonzero] using nz

/-- The local formula on the square classes occurring on this surface.
At ramified primes the second argument is a unit. For the unramified
quadratic extension the norm condition is even valuation. -/
noncomputable def localSign (M : ℕ) (t : ℤ_[p]) : ℤ :=
  if p ∣ M then quadraticChar (ZMod p) (PadicInt.toZMod t)
  else if p = 2 then (if M % 8 = 1 then 1 else (-1)^t.valuation)
  else quadraticChar (ZMod p) (M:ZMod p) ^ t.valuation

theorem constant_sign {L : List ℕ} (f : Factors L) (nd : L.Nodup)
    {u v x y z : ℤ_[p]} (h : On (L.prod:ℤ_[p]) u v x y z) (nz : Primitive u v x y z)
    {a b : ℤ_[p]} (ha : a = u ∨ a = v) (hb : b = u+v ∨ b = u+2*v) :
    localSign L.prod (a*b) = if p ∈ L then -1 else 1 := by
  have pp : p.Prime := Fact.out
  unfold localSign
  by_cases hd : p ∣ L.prod
  · have mem := f.mem pp hd
    rw [ite_eq_left hd,ite_eq_left mem,quadraticChar_neg_one_iff_not_isSquare]
    exact ramified (f p mem).2 ((nat_val L.prod).trans
      (Nat.factorization_eq_one_of_squarefree (f.squarefree nd) pp hd)) h nz a b ha hb
  rw [ite_eq_right hd,ite_eq_right (show p ∉ L from fun t => hd (List.dvd_prod t))]
  by_cases e : p = 2
  · subst p
    rw [ite_eq_left rfl]
    rcases residue f with g|g
    · rw [ite_eq_left g]
    rw [ite_eq_right (by omega)]
    have r : eight (L.prod:ℤ_[2]) = 5 := by
      rw [map_natCast,show (↑L.prod : ZMod (2^3)) = ↑(L.prod%8) by simp,g]
      decide
    exact (dyadic r h nz a b ha hb).neg_one_pow
  rw [ite_eq_right e]
  by_cases sq : IsSquare (L.prod:ZMod p)
  · rw [(quadraticChar_one_iff_isSquare (by rwa [Ne,ZMod.natCast_eq_zero_iff])).mpr sq,one_pow]
  rw [quadraticChar_neg_one_iff_not_isSquare.mpr sq]
  exact (inert (by rwa [map_natCast]) h nz a b ha hb).neg_one_pow

def Evaluation (M : ℕ) (p : ℕ) [Fact p.Prime] (s : ℤ) : Prop :=
  ∃ u v x y z : ℤ_[p], On (M:ℤ_[p]) u v x y z ∧ Primitive u v x y z ∧
    ((IsSquare (M:ℚ_[p]) ∧ s = 1) ∨
      ∃ a b, (a = u ∨ a = v) ∧ (b = u+v ∨ b = u+2*v) ∧
        a*b ≠ 0 ∧ s = localSign M (a*b))

theorem evaluation_exists {M : ℕ} (sol : Soluble (M:ℚ_[p])) :
    ∃ s, Evaluation M p s := by
  obtain ⟨u,v,x,y,z,h,nz⟩ := sol
  obtain ⟨c,a,b,d,e,g,n,ha,hb,_,_,_,eq,prim⟩ := projective h nz
  by_cases hs : IsSquare (M:ℚ_[p])
  · exact ⟨1,a,b,d,e,g,eq,prim,.inl ⟨hs,rfl⟩⟩
  obtain ⟨one,two⟩ := chart_coverage hs h nz
  have A : ∃ l, (l = a ∨ l = b) ∧ l ≠ 0 := by
    rcases one with m|m
    · exact ⟨a,.inl rfl,PadicInt.coe_ne_zero.mp (ha.trans_ne (mul_ne_zero n m))⟩
    · exact ⟨b,.inr rfl,PadicInt.coe_ne_zero.mp (hb.trans_ne (mul_ne_zero n m))⟩
  have B : ∃ l, (l = a+b ∨ l = a+2*b) ∧ l ≠ 0 := by
    rcases two with m|m
    · refine ⟨a+b,.inl rfl,PadicInt.coe_ne_zero.mp ?_⟩
      rw [PadicInt.coe_add,ha,hb,← mul_add]; exact mul_ne_zero n m
    · refine ⟨a+2*b,.inr rfl,PadicInt.coe_ne_zero.mp ?_⟩
      push_cast
      rw [show ((2:ℤ_[p]):ℚ_[p]) = 2 by simpa using PadicInt.coe_natCast (p := p) 2,
        ha,hb,show c*u+2*(c*v) = c*(u+2*v) by ring]
      exact mul_ne_zero n m
  obtain ⟨l,hl,nl⟩ := A
  obtain ⟨r,hr,nr⟩ := B
  exact ⟨_,a,b,d,e,g,eq,prim,.inr ⟨l,r,hl,hr,mul_ne_zero nl nr,rfl⟩⟩

theorem evaluation_eq {L : List ℕ} (f : Factors L) (nd : L.Nodup)
    {s : ℤ} (e : Evaluation L.prod p s) : s = if p ∈ L then -1 else 1 := by
  obtain ⟨u,v,x,y,z,h,nz,hs⟩ := e
  rcases hs with ⟨⟨r,hr⟩,rfl⟩ | ⟨a,b,ha,hb,_,rfl⟩
  · have he : p ∉ L := by
      intro t
      have hp := (f p t).1
      have ev := congrArg Padic.valuation hr
      rw [Padic.valuation_natCast,← Nat.factorization_def _ hp,
        Nat.factorization_eq_one_of_squarefree (f.squarefree nd) hp (List.dvd_prod t),
        ← sq,Padic.valuation_pow] at ev
      norm_num at ev
      omega
    rw [ite_eq_right he]
  · exact constant_sign f nd h nz ha hb

def AdelicSigns (M : ℕ) (s : ℕ → ℤ) : Prop :=
  Soluble (M:ℝ) ∧ IsSquare (M:ℝ) ∧ s 0 = 1 ∧ ∀ p : ℕ, ∀ [Fact p.Prime], Evaluation M p (s p)

theorem adelic {L : List ℕ} (f : Factors L) (nd : L.Nodup) :
    AdelicSigns L.prod (fun p => if p ∈ L then -1 else 1) := by
  refine ⟨real_place _,⟨Real.sqrt L.prod,by rw [← sq,Real.sq_sqrt (by positivity)]⟩,
    ite_eq_right (fun t => (f 0 t).1.ne_zero rfl),?_⟩
  intro p hp
  obtain ⟨s,hs⟩ := evaluation_exists (padic_place f p)
  rw [evaluation_eq f nd hs] at hs
  exact hs

def liftInv (s : ℤ) : ℚ := if s = -1 then 1/2 else 0

/-- A sign family can only be nontrivial at ramified places. -/
theorem support {L : List ℕ} (f : Factors L) (nd : L.Nodup)
    {s : ℕ → ℤ} (hs : AdelicSigns L.prod s) (v : ℕ) (hv : v = 0 ∨ v.Prime) :
    s v = if v ∈ L then -1 else 1 := by
  rcases hv with rfl|hv
  · rw [ite_eq_right (fun t => (f 0 t).1.ne_zero rfl),hs.2.2.1]
  have : Fact v.Prime := ⟨hv⟩
  exact evaluation_eq f nd (hs.2.2.2 v)

theorem invariant_sum {L : List ℕ} (f : Factors L) (nd : L.Nodup)
    {s : ℕ → ℤ} (hs : AdelicSigns L.prod s) :
    ∑ p ∈ L.toFinset, liftInv (s p) = (L.length : ℚ)/2 := by
  calc
    _ = ∑ _ ∈ L.toFinset, (1/2 : ℚ) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hp' := List.mem_toFinset.mp hp
      rw [support f nd hs p (.inr (f _ hp').1),ite_eq_left hp']
      exact ite_eq_left rfl
    _ = _ := by rw [Finset.sum_const,List.toFinset_card_of_nodup nd,nsmul_eq_mul]; ring

def Orthogonal (L : List ℕ) : Prop :=
  ∃ s, AdelicSigns L.prod s ∧
    ((∑ p ∈ L.toFinset, liftInv (s p) : ℚ) : AddCircle (1:ℚ)) = 0

theorem orthogonal_iff {L : List ℕ} (f : Factors L) (nd : L.Nodup) :
    Orthogonal L ↔ Even L.length := by
  constructor
  · rintro ⟨s,hs,e⟩
    rw [invariant_sum f nd hs,AddCircle.coe_eq_zero_iff] at e
    obtain ⟨n,hn⟩ := e
    rw [zsmul_eq_mul,mul_one,eq_div_iff (by norm_num)] at hn
    have en : n*2 = (L.length:ℤ) := by exact_mod_cast hn
    exact ⟨n.toNat,by omega⟩
  · rintro ⟨n,hn⟩
    refine ⟨_,adelic f nd,?_⟩
    rw [invariant_sum f nd (adelic f nd),AddCircle.coe_eq_zero_iff]
    refine ⟨(n:ℤ),?_⟩
    rw [hn,zsmul_eq_mul]
    push_cast
    ring

end Surface
end TranscendentalK3AndEtaleBrauerObstructions
