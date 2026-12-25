import TwistCompatibility.Elliptic.Boundary.Read

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary
open TwistCompatibility.Upstream.Graph (pair)

def represents (P : Ports F 2) (p : Pair) (x : ℕ) :=
  P.E p = colE x ∧ P.F p = colF x ∧ P.h p = colH x ∧ P.c p = colC x

def nonzeroPairs : List Pair := [![1,0],![0,1],![1,1]]

theorem nonzero_mem (p : Pair) : p ∈ nonzeroPairs ↔ p ≠ 0 := by
  revert p
  decide +kernel

theorem first (x y : ℕ) : represents (planePorts x y) ![1,0] x := by
  simp [represents,planePorts,combine]

theorem second (x y : ℕ) : represents (planePorts x y) ![0,1] y := by
  simp [represents,planePorts,combine]

theorem third (x y : ℕ) : represents (planePorts x y) ![1,1] (x ^^^ y) := by
  simp [represents,planePorts,combine,colE_xor,colF_xor,colH_xor,colC_xor]

theorem parameter_of_code (x y t : ℕ) (ht : t ∈ triple x y) :
    ∃ p, p ≠ 0 ∧ represents (planePorts x y) p t := by
  simp [triple] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨_,by decide +kernel,first _ _⟩
  · exact ⟨_,by decide +kernel,second _ _⟩
  · exact ⟨_,by decide +kernel,third _ _⟩

theorem code_of_parameter (x y : ℕ) (p : Pair) (hp : p ≠ 0) :
    ∃ t ∈ triple x y, represents (planePorts x y) p t := by
  rw [← nonzero_mem] at hp
  simp [nonzeroPairs] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨_,by simp [triple],first _ _⟩
  · exact ⟨_,by simp [triple],second _ _⟩
  · exact ⟨_,by simp [triple],third _ _⟩

theorem adjusted_read {P : Ports F 2} {p : Pair} {t : ℕ} (hr : represents P p t)
    (a b : ℕ) (ha : a ∈ [0,1]) (hb : b ∈ [0,1]) :
    (P.adjusted a b).E p = read₂ (e t) ∧ (P.adjusted a b).F p = read₂ (f t a b) := by
  simp only [Ports.adjusted, LinearMap.add_apply, LinearMap.smul_apply, read_e, read_f t a b ha hb,
    hr.1,hr.2.1,hr.2.2.1,hr.2.2.2,and_self]

theorem port_pair {P : Ports F 2} {p q : Pair} {x y : ℕ}
    (hp : represents P p x) (hq : represents P q y) :
    pair (P.E p) (P.E q) + pair (P.E p) (P.h q) + pair (P.h p) (P.E q) +
      pair (P.F p) (P.c q) + pair (P.c p) (P.F q) = form (vec x) (vec y) := by
  simp only [hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hq.1,hq.2.1,hq.2.2.1,hq.2.2.2]
  simp [pair,colE,colH,colC,colF,form]
  grind

theorem triple_orthogonal {x y : ℕ} (h : ox x y = false) :
    ∀ u ∈ triple x y, ∀ v ∈ triple x y, form (vec u) (vec v) = 0 := by
  have hxy : form (vec x) (vec y) = 0 := by rw [ox_eq,h];rfl
  have hyx := alternating.eq_iff.mp hxy
  intro u hu v hv
  simp [triple] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    simp only [vec_xor,map_add,LinearMap.add_apply,hxy,hyx,alternating _,add_zero]

theorem ports_isotropic {x y : ℕ} (h : ox x y = false) : (planePorts x y).Isotropic := by
  intro p q
  by_cases hp : p = 0
  · simp [hp,pair]
  by_cases hq : q = 0
  · simp [hq,pair]
  obtain ⟨u,hu,hp'⟩ := code_of_parameter x y _ hp
  obtain ⟨v,hv,hq'⟩ := code_of_parameter x y _ hq
  rw [port_pair hp' hq']
  exact triple_orthogonal h _ hu _ hv

end TwistCompatibility.Elliptic.Boundary
