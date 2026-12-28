import GracefulTreeLabelingAndDecompositions.GtlDeltaGraph
import GracefulTreeLabelingAndDecompositions.GtlDeltaCover

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {m n : ℕ} {f : V → ℕ} {g : W → ℕ} {c : W → Fin 2}

def deltaLabel (m n : ℕ) (f : V → ℕ) (g : W → ℕ) (c : W → Fin 2) (x : V × W) :=
  grid m n c g (f x.1) x.2

theorem delta_inj (u : IsGraceful G m f) (v : IsGraceful H n g) :
    Function.Injective (deltaLabel m n f g c) := by
  intro x y e
  obtain ⟨r,s⟩ := grid_inj v (u.bound x.1) (u.bound y.1) e
  exact Prod.ext (u.inj r) s

theorem delta_cover [Fintype V] (u : IsGraceful G m f) (v : IsGraceful H n g)
    (b : Fintype.card V = m+1) (c : H.Coloring (Fin 2)) (a : Sym2 V → W) :
    Covers (delta G H a) (m+(m+1)*n) (deltaLabel m n f g c) := by
  intro d p t
  obtain ⟨q,r,l,w,z⟩ := radix_split (m := m) (n := n+1) (d := d)
    (by rw [Nat.mul_succ]; omega)
  by_cases j : r = 0
  · have h : 1 ≤ q := by
      by_contra! e
      rw [show q = 0 by omega,Nat.zero_mul] at z
      omega
    obtain ⟨x,y,e,r'⟩ := u.covers q h l
    refine ⟨_,_,delta_horizontal H a e,?_⟩
    change gap (grid m n c g (f x) (a s(x,y))) (grid m n c g (f y) (a s(x,y))) = d
    rw [grid_shift c g (u.bound x) (u.bound y),r']
    omega
  · obtain ⟨i,x,y,h,e,r'⟩ := grid_internal v c l (by omega : 0 < r) w
    obtain ⟨b',t'⟩ := hits_all u b h
    refine ⟨_,_,delta_vertical G a b' e,?_⟩
    exact (show gap (grid m n c g (f b') x) (grid m n c g (f b') y) = d by
      rw [t',r',← z])

end GracefulTreeLabelingAndDecompositions
