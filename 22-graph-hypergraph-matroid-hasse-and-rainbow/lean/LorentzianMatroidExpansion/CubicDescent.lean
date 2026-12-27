module
public import LorentzianMatroidExpansion.PolarTables
public import LorentzianMatroidExpansion.WalkDescent

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion
open Finset

open Walk
variable {I : Type} [Fintype I]

theorem spectral_zero_iff (G : Graph I) : G.Spectral 0 ↔ OnePos G.w := by
  constructor
  · intro h
    apply one_of_cut G.symm (functional G.deg)
    intro f hf
    change G.total f = 0 at hf
    simpa [hf, form, Graph.cross] using h f
  intro h f
  rcases G.mass_nn.eq_or_lt with he | hm
  · have hd := (sum_eq_zero_iff_of_nonneg (fun i _ => G.deg_nn i)).mp he.symm
    have hw (i j : I) := G.row_zero (hd i (mem_univ i)) j
    simp [Graph.cross, hw, ← he]
  have m : form G.w 1 1 = G.mass := by simp [form, Graph.mass, Graph.deg]
  have t : form G.w 1 f = G.total f := by
    rw [Symm.flip G.symm]
    simp [form,Graph.total,Graph.deg,sum_mul]
  have e := h 1 f (m.symm ▸ hm)
  rw [m,t,mul_comm] at e
  simpa [form, Graph.cross] using (le_div_iff₀ hm).mpr e

variable {p : Table I} {v : Vec I}

def pairGraph (hp : NN p) (hv : ∀ i, 0 < v i) : Graph I where
  w i j := hess (deriv v p) 0 i j * v i * v j
  nn i j := mul_nonneg (mul_nonneg (hp.deriv (fun a => (hv a).le) _) (hv i).le) (hv j).le
  symm i j := by rw [hsymmetric _ _ i j]; ring

def cubicLinks (hp : NN p) (hv : ∀ i, 0 < v i) : (pairGraph hp hv).Links where
  atVertex i := {
    w := fun j k => v i * (hess (slot p i) 0 j k * v j * v k)
    nn := fun j k => mul_nonneg (hv i).le
      (mul_nonneg (mul_nonneg (hp _) (hv j).le) (hv k).le)
    symm := fun j k => by rw [hsymmetric _ _ j k]; ring }
  degree i j := by
    simp only [Graph.deg, pairGraph, hess, slot, deriv, sum_mul]
    apply sum_congr rfl
    intro k _
    rw [Multiset.cons_swap k i, Multiset.cons_swap k j]
    ring
  marginal j k := by
    simp only [pairGraph, hess, slot, deriv, sum_mul, mul_assoc]

theorem cubic_descent (hp : NN p) (hv : ∀ i, 0 < v i)
    (hc : (pairGraph hp hv).Connected) (ht : ∀ i, OnePos (hess (slot p i) 0)) :
    OnePos (hess (deriv v p) 0) := by
  have e : (pairGraph hp hv).Spectral 0 := by
    simpa using (pairGraph hp hv).trickle (cubicLinks hp hv) hc
      (show (0 : ℝ) < 1/2 by norm_num) (fun i =>
        (spectral_zero_iff _).mpr (((ht i).diag v).scale (hv i).le))
  apply ((spectral_zero_iff _).mp e).transfer (fun x i => x i / v i)
  intro x y
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [pairGraph]
  have h := hv i
  have k := hv j
  field_simp

theorem support_connected [DecidableEq I] {d : ℕ} (he : MConvex d p)
    (G : Graph I) (hG : ∀ i j, 0 < G.w i j ↔
      ∃ s : Multiset I, s.card + 2 = d ∧ 0 < p (i ::ₘ j ::ₘ s)) : G.Connected := by
  intro f hf x y hx hy
  have link (i j : I) (s : Multiset I) (hs : s.card + 2 = d)
      (h : 0 < p (i ::ₘ j ::ₘ s)) := hf _ _ ((hG i j).mpr ⟨s,hs,h⟩)
  obtain ⟨a,_,ha⟩ := (sum_pos_iff_of_nonneg (fun j _ => G.nn x j)).mp hx
  obtain ⟨b,_,hb⟩ := (sum_pos_iff_of_nonneg (fun j _ => G.nn y j)).mp hy
  obtain ⟨s,hs,ha⟩ := (hG x a).mp ha
  obtain ⟨t,ht,hb⟩ := (hG y b).mp hb
  have same (u : I) (hu : u ∈ y ::ₘ b ::ₘ t) : f u = f y := by
    rcases Multiset.mem_cons.mp hu with rfl | hu
    · rfl
    obtain ⟨w,hw⟩ := Multiset.exists_cons_of_mem hu
    rw [hw] at hb
    exact (link _ _ w (by have := congrArg Multiset.card hw; simp at this; omega) hb).symm
  by_cases hx' : x ∈ y ::ₘ b ::ₘ t
  · exact same x hx'
  obtain ⟨z,hz,ez⟩ := he (a ::ₘ s) (y ::ₘ b ::ₘ t) x (by simp;omega)
    (by simp;omega) ha hb (by rw [Multiset.count_eq_zero_of_notMem hx']; exact Nat.zero_le _)
  exact (link _ _ _ hs ha).trans ((link _ _ _ hs ez).symm.trans
    (same z (Multiset.count_pos.mp (Nat.zero_lt_of_lt hz))))

theorem mixed_connected [DecidableEq I] {vs : List (Vec I)}
    (hp : NN p) (he : MConvex (vs.length+3) p)
    (hw : ∀ u ∈ vs, ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    (pairGraph (hp.mix fun u hu i => (hw u hu i).le) hv).Connected := by
  apply support_connected he
  intro i j
  simp only [pairGraph, hess, mul_pos_iff_of_pos_right (hv j), mul_pos_iff_of_pos_right (hv i)]
  have pos : ∀ u ∈ v :: vs, ∀ i, 0 < u i := by simp [hv]; exact hw
  rw [← mix_cons, mix_support hp pos]
  simp

end LorentzianMatroidExpansion
