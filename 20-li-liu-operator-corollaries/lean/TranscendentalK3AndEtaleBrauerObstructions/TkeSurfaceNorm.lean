import TranscendentalK3AndEtaleBrauerObstructions.TkeSurfaceAdelic
import TranscendentalK3AndEtaleBrauerObstructions.TkeSpinorMeyer
import TranscendentalK3AndEtaleBrauerObstructions.TkeQuaternionChange

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Surface


variable {p : ℕ} [Fact p.Prime]

def NormValue {F : Type*} [Field F] (m t : F) : Prop :=
  ∃ x y, x^2 - m*y^2 = t

theorem norm_scale {F : Type*} [Field F] {m t : F} (h : NormValue m t) (c : F) :
    NormValue m (t*c^2) := by
  obtain ⟨x,y,rfl⟩ := h
  exact ⟨x*c,y*c,by ring⟩

theorem split_value {F : Type*} [Field F] [NeZero (2:F)] {m : F} (hm : m ≠ 0)
    (e : IsSquare m) (t : F) : NormValue m t := by
  obtain ⟨s,rfl⟩ := e
  have hs := left_ne_zero_of_mul hm
  refine ⟨(t+1)/2,(t-1)/(2*s),?_⟩
  field_simp
  ring

theorem norm_unit {M t : ℤ_[p]} (ht : IsUnit t) (hm : IsUnit M)
    (h₂ : p = 2 → PadicInt.toZModPow 3 M = 5) :
    NormValue (M:ℚ_[p]) (t:ℚ_[p]) := by
  suffices ∃ x y z : ℤ_[p], x ≠ 0 ∧ -t*x^2+(y^2-M*z^2) = 0 by
    obtain ⟨x,y,z,hx,e⟩ := this
    have h : (x:ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr hx
    have g := congrArg (fun w : ℤ_[p] => (w:ℚ_[p])) e
    push_cast at g
    refine ⟨y/(x:ℚ_[p]),z/(x:ℚ_[p]),?_⟩
    field_simp
    linear_combination g
  by_cases hp : p = 2
  · subst p
    have table : ∀ a b : ZMod (2^3), a*b=1 → ∃ y z, -a+(y^2-5*z^2)=0 := by
      decide +kernel
    obtain ⟨r,hr⟩ := ht.exists_right_inv
    obtain ⟨y,z,g⟩ := table (eight t) (eight r) (by rw [← map_mul,hr,map_one])
    obtain ⟨x,hx,h⟩ := Meyer.dyadic_lift (s := (y.val:ℤ_[2])^2 - M*z.val^2) ht.neg
      (by simpa only [map_add,map_neg,map_sub,map_mul,map_pow,h₂ rfl,map_natCast,
        ZMod.natCast_zmod_val,eight] using g)
    exact ⟨x,_,_,hx,h⟩
  obtain ⟨y,z,g⟩ := Meyer.odd_residue (a := -t) hp isUnit_one hm.neg
  rw [one_mul,neg_mul,add_assoc,← sub_eq_add_neg] at g
  obtain ⟨x,hx,h⟩ := Meyer.odd_lift hp ht.neg g
  exact ⟨x,y,z,hx,h⟩

theorem even_norm {M t : ℤ_[p]} (hm : IsUnit M) (h₂ : p = 2 → PadicInt.toZModPow 3 M = 5)
    (h : Even t.valuation) : NormValue (M:ℚ_[p]) (t:ℚ_[p]) := by
  by_cases e : t = 0
  · exact ⟨0,0,by simp [e]⟩
  obtain ⟨k,hk⟩ := h
  have eq := PadicInt.unitCoeff_spec e
  rw [hk,pow_add,← sq] at eq
  have v := norm_scale (norm_unit (PadicInt.unitCoeff e).isUnit hm h₂) ((p:ℚ_[p])^k)
  rw [eq]
  push_cast
  exact v

theorem square_integral {a : ℚ_[p]} {t : ℤ_[p]} (e : a^2 = t) :
    ∃ b : ℤ_[p], (b:ℚ_[p]) = a ∧ b^2 = t := by
  have h := congrArg norm e
  rw [norm_pow,PadicInt.norm_coe] at h
  have g : ‖a‖ ≤ 1 := by nlinarith [PadicInt.norm_le_one t]
  refine ⟨⟨a,g⟩,rfl,PadicInt.ext ?_⟩
  exact e

theorem ramified_norm {M t : ℤ_[p]} (hm : M.valuation = 1)
    (h : NormValue (M:ℚ_[p]) (t:ℚ_[p])) : IsSquare (PadicInt.toZMod t) := by
  obtain ⟨x,y,e⟩ := h
  have dm : PadicInt.toZMod M = 0 := by
    by_contra g
    rw [val_unit g] at hm
    contradiction
  have hy : ‖y‖ ≤ 1 := by
    by_contra! g
    have ny : y ≠ 0 := by rintro rfl; norm_num at g
    let w : ℤ_[p] := ⟨y⁻¹,by
      change ‖y⁻¹‖ ≤ 1
      rw [norm_inv]
      exact (inv_lt_one_of_one_lt₀ g).le⟩
    have dw : PadicInt.toZMod w = 0 := by
      rw [Ternary.mod_zero,PadicInt.not_isUnit_iff,← PadicInt.norm_coe]
      change ‖y⁻¹‖ < 1
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ g
    obtain ⟨b,_,eq⟩ := square_integral (a := x/y) (t := t*w^2+M) (by
      push_cast
      change (x/y)^2 = (t:ℚ_[p])*(y⁻¹)^2 + M
      field_simp
      linear_combination e)
    have db : PadicInt.toZMod b = 0 := by
      simpa [dw,dm] using congrArg PadicInt.toZMod eq
    have bad := ramified_cancel (w := 1) hm (by
      rw [one_pow,mul_one,show M = b^2 - t*w^2 by linear_combination -eq]
      exact dvd_sub (pow_dvd_pow_of_dvd (div_red.mp db) 2)
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (div_red.mp dw) 2) _))
    exact one_ne_zero ((map_one _).symm.trans bad)
  let v : ℤ_[p] := ⟨y,hy⟩
  obtain ⟨b,_,eq⟩ := square_integral (a := x) (t := t+M*v^2) (by
    push_cast
    exact sub_eq_iff_eq_add.mp e)
  refine ⟨PadicInt.toZMod b,?_⟩
  have g := congrArg PadicInt.toZMod eq
  simpa [dm,sq] using g.symm

theorem unramified_norm {L : List ℕ} (f : Factors L) (hd : ¬ p ∣ L.prod)
    {u v x y z : ℤ_[p]} (h : On (L.prod:ℤ_[p]) u v x y z) (nz : Primitive u v x y z)
    {a b : ℤ_[p]} (ha : a = u ∨ a = v) (hb : b = u+v ∨ b = u+2*v) :
    NormValue ((L.prod:ℤ_[p]):ℚ_[p]) ((a*b:ℤ_[p]):ℚ_[p]) := by
  have ne : PadicInt.toZMod (L.prod:ℤ_[p]) ≠ 0 := by
    rwa [map_natCast,Ne,ZMod.natCast_eq_zero_iff]
  have unit : IsUnit (L.prod:ℤ_[p]) := by rwa [Ne,Ternary.mod_zero,not_not] at ne
  have done (e : ∃ s : ℤ_[p], s^2 = L.prod) :
      NormValue ((L.prod:ℤ_[p]):ℚ_[p]) ((a*b:ℤ_[p]):ℚ_[p]) := by
    obtain ⟨s,hs⟩ := e
    apply split_value (PadicInt.coe_ne_zero.mpr unit.ne_zero)
    exact ⟨s,by rw [← sq,← PadicInt.coe_pow,hs]⟩
  by_cases e : p = 2
  · subst p
    have r : eight (L.prod:ℤ_[2]) = ↑(L.prod % 8) := by rw [map_natCast]; simp
    rcases residue f with g|g
    · exact done (Ternary.dyadic_one (by rw [r,g]; decide))
    have m : eight (L.prod:ℤ_[2]) = 5 := by rw [r,g]; decide
    exact even_norm unit (fun _ => m) (dyadic m h nz a b ha hb)
  by_cases sq : IsSquare (PadicInt.toZMod (L.prod:ℤ_[p]))
  · exact done (root_unit e ne sq)
  exact even_norm unit (fun t => (e t).elim) (inert sq h nz a b ha hb)

theorem chart_norm_iff {L : List ℕ} (f : Factors L) (nd : L.Nodup)
    {u v x y z : ℤ_[p]} (h : On (L.prod:ℤ_[p]) u v x y z) (nz : Primitive u v x y z)
    {a b : ℤ_[p]} (ha : a = u ∨ a = v) (hb : b = u+v ∨ b = u+2*v)
    (an : a ≠ 0) : NormValue (L.prod:ℚ_[p]) ((b:ℚ_[p])/a) ↔ p ∉ L := by
  have na := PadicInt.coe_ne_zero.mpr an
  have pr : p.Prime := Fact.out
  constructor
  · intro g t
    have eq := (nat_val (p := p) L.prod).trans
      (Nat.factorization_eq_one_of_squarefree (f.squarefree nd) pr (List.dvd_prod t))
    apply ramified (f _ t).2 eq h nz a b ha hb
    apply ramified_norm eq
    rw [PadicInt.coe_natCast,PadicInt.coe_mul,
      show (a:ℚ_[p])*b = b/(a:ℚ_[p])*a^2 by field_simp]
    exact norm_scale g a
  intro t
  have k := norm_scale (unramified_norm f (fun d => t (f.mem pr d)) h nz ha hb)
    (a:ℚ_[p])⁻¹
  rw [PadicInt.coe_natCast,PadicInt.coe_mul,
    show (a:ℚ_[p])*b*(a:ℚ_[p])⁻¹^2 = b/(a:ℚ_[p]) by field_simp] at k
  exact k

end Surface
end TranscendentalK3AndEtaleBrauerObstructions
