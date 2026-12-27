import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbEisenFactor
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbEisenCharacter
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbCubicLocalFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers

namespace Eisen

variable {p : ℕ} {L : List ℕ} {x y a b : E}

def twist (x : E) := (x.norm:E)*x

lemma twist_mul (x y : E) : twist (x*y) = twist x * twist y := by
  simp only [twist,map_mul,Int.cast_mul]
  ring

def Trace : List ℕ → E → E → Prop
  | [],_,r => r = 1
  | q::l,z,r => ∃ u v : E, u^3 = 1 ∧
      (∀ ρ : E →+* ZMod q, ρ (twist z)^((q-1)/3) = ρ u) ∧ Trace l z v ∧ r = u*v

lemma trace_mul (h : Trace L x a) (g : Trace L y b) : Trace L (x*y) (a*b) := by
  induction L generalizing a b with
  | nil => simp [Trace] at h g; simp [Trace,h,g]
  | cons p l ih =>
    obtain ⟨u,v,hu,hρ,hv,rfl⟩ := h
    obtain ⟨u',v',hu',hρ',hv',rfl⟩ := g
    exact ⟨u*u',v*v',by rw [mul_pow,hu,hu',one_mul],fun ρ => by
      rw [twist_mul,map_mul,mul_pow,hρ,hρ',map_mul],ih hv hv',by ring⟩

def Clean (L : List ℕ) (x : E) := ∀ q ∈ L, ∀ ρ : E →+* ZMod q, ρ (twist x) ≠ 0

lemma trace_const (h : Cubic.Places L) (ha : a^3 = 1)
    (e : ∀ q ∈ L, ∀ ρ : E →+* ZMod q, ρ (twist x)^((q-1)/3) = ρ a) :
    Trace L x (a^L.length) := by
  induction L with
  | nil => simp [Trace]
  | cons q l ih =>
    exact ⟨a,_,ha,e q (by simp),ih (fun r hr => h r (by simp [hr]))
      (fun r hr => e r (by simp [hr])),by rw [List.length_cons,pow_succ']⟩

lemma modPower [Fact p.Prime] (hp : p%9=4) {r : ZMod p} (hr : r ≠ 0) :
    (r^3)^((p-1)/3) = 1 := by
  rw [← pow_mul,show 3*((p-1)/3)=p-1 by omega,ZMod.pow_card_sub_one_eq_one hr]

lemma trace_root (h : Cubic.Places L) (e : Clean L x)
    (ha : a^3 = 1) (hx : ∃ t : E, twist x = a*t^3) : Trace L x (a^L.length) := by
  obtain ⟨t,ht⟩ := hx
  apply trace_const h ha
  intro q hq ρ
  have : Fact q.Prime := ⟨(h q hq).1⟩
  have ne := e q hq ρ
  have hr := (h q hq).2.1
  rw [ht,map_mul,map_pow] at ne ⊢
  rw [mul_pow,modPower hr (by intro hz; simp [hz] at ne),mul_one,
    show (q-1)/3 = 3*((q-1)/9)+1 by omega,pow_succ,pow_mul,← map_pow,ha,
    map_one,one_pow,one_mul]

lemma trace_unique (h : Cubic.Places L) (e : Trace L x a) (f : Trace L x b) : a = b := by
  induction L generalizing a b with
  | nil => simp [Trace] at e f; rw [e,f]
  | cons q L ih =>
    obtain ⟨u,v,hu,hρ,hv,rfl⟩ := e
    obtain ⟨u',v',hu',hρ',hv',rfl⟩ := f
    have hq := (h q (by simp)).2.1
    have : Fact q.Prime := ⟨(h q (by simp)).1⟩
    obtain ⟨χ,hχ,h3⟩ := existsCubic q (by omega)
    obtain ⟨ρ,_⟩ := residue (normJacobi hχ h3)
    have he := (hρ ρ).symm.trans (hρ' ρ)
    obtain ⟨i,hi,ei⟩ := primitive.eq_pow_of_pow_eq_one hu
    obtain ⟨j,hj,ej⟩ := primitive.eq_pow_of_pow_eq_one hu'
    rw [← ei,← ej,map_pow,map_pow] at he
    have hi' := (root_prim (by omega : q ≠ 3) ρ).pow_inj hi hj he
    rw [← ei,← ej,hi',ih (fun r hr => h r (by simp [hr])) hv hv']

lemma trace_jacobi [Fact p.Prime] (hp : p%3 = 1) (h : Cubic.Places L)
    {χ : MulChar (ZMod p) E} (hn : χ ≠ 1) (h3 : χ^3=1) (e : Clean L (jacobiSum χ χ)) :
    Trace L (jacobiSum χ χ) (χ (L.prod:ZMod p)^2) := by
  induction L with
  | nil => simp [Trace]
  | cons q l ih =>
    have hq := (h q (by simp)).2.1
    have : Fact q.Prime := ⟨(h q (by simp)).1⟩
    have ht : twist (jacobiSum χ χ) = (p:E)*jacobiSum χ χ := by
      rw [twist,normJacobi hn h3,Int.cast_natCast]
    have ne : q ≠ p := by
      rintro rfl
      obtain ⟨ρ,_⟩ := residue (normJacobi hn h3)
      have := e q (by simp) ρ
      simp [ht] at this
    have eq : χ (q:ZMod p)^3=1 := by
      rw [← MulChar.pow_apply' _ (by decide : 3 ≠ 0),h3]
      exact MulChar.one_apply (isUnit_iff_ne_zero.mpr (CharP.cast_ne_zero_of_ne_of_prime _
        (Fact.out (p := q.Prime)) ne.symm))
    refine ⟨χ (q:ZMod p)^2,_,by rw [← pow_mul,mul_comm,pow_mul,eq,one_pow],?_,
      ih (fun r hr => h r (by simp [hr])) (fun r hr => e r (by simp [hr])),?_⟩
    · intro ρ
      rw [ht]
      exact reciprocity hn h3 ne hq ρ ((root_prim (by omega : q ≠ 3) ρ).ne_one (by decide))
    rw [List.prod_cons,Nat.cast_mul,map_mul,mul_pow]

end Eisen

end OddOrderTranscendentalBrauerAndEnriquesTowers
