module
public import InterlacingAndEntropy.MatchingInterlace

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Matching
open Finset
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

def tetrahedron : SimpleGraph (Fin 4) := ⊤

def cube : SimpleGraph (Fin 8) := SimpleGraph.fromRel fun i j =>
  Nat.xor i.val j.val = 1 ∨ Nat.xor i.val j.val = 2 ∨ Nat.xor i.val j.val = 4

/-- Outer pentagon, spokes and inner star, numbered cyclically. -/
def petersen : SimpleGraph (Fin 10) := SimpleGraph.fromRel fun i j =>
  (i.val < 5 ∧ j.val = (i.val + 1) % 5) ∨ j.val = i.val + 5 ∨
    (5 ≤ i.val ∧ j.val = 5 + (i.val + 2) % 5)

instance tetrahedronDec : DecidableRel tetrahedron.Adj := by
  unfold tetrahedron
  infer_instance

instance cubeDec : DecidableRel cube.Adj := by
  unfold cube
  infer_instance

instance petersenDec : DecidableRel petersen.Adj := by
  unfold petersen
  infer_instance

variable [DecidableRel G.Adj] {R : Type} [CommRing R] (x : R)
  {S T U W Y : Finset V} {a b c : V} {p q r s : R}

omit [DecidableEq V] in
theorem filter_nbr (i : V) (S : Finset V) : nbr G S i = S.filter (G.Adj i) := by
  ext v
  exact (mem_nbr G).trans mem_filter.symm

theorem evaluate_zero (i : V) (hp : value G T x = p)
    (h : i ∈ S ∧ S.filter (G.Adj i) = ∅ ∧ S.erase i = T) :
    value G S x = x*p - 0 := by
  rw [deletion G h.1,filter_nbr,h.2.1,h.2.2,hp,sum_empty]

theorem evaluate_one (i a : V) (hp : value G T x = p) (hq : value G U x = q)
    (h : i ∈ S ∧ S.filter (G.Adj i) = {a} ∧ S.erase i = T ∧ T.erase a = U) :
    value G S x = x*p - q := by
  obtain ⟨hi,he,hT,hU⟩ := h
  rw [deletion G hi,filter_nbr,he,hT,hp,sum_singleton,hU,hq]

theorem evaluate_two (i a b : V) (hp : value G T x = p) (hq : value G U x = q)
    (hr : value G W x = r) (h : i ∈ S ∧ S.filter (G.Adj i) = {a,b} ∧ a ≠ b ∧
      S.erase i = T ∧ T.erase a = U ∧ T.erase b = W) :
    value G S x = x*p - (q+r) := by
  obtain ⟨hi,he,hn,hT,hU,hW⟩ := h
  rw [deletion G hi,filter_nbr,he,hT,hp,sum_pair hn,hU,hq,hW,hr]

theorem evaluate_three (i a b c : V) (hp : value G T x = p) (hq : value G U x = q)
    (hr : value G W x = r) (hs : value G Y x = s)
    (h : i ∈ S ∧ S.filter (G.Adj i) = {a,b,c} ∧ a ∉ ({b,c} : Finset V) ∧ b ≠ c ∧
      S.erase i = T ∧ T.erase a = U ∧ T.erase b = W ∧ T.erase c = Y) :
    value G S x = x*p - (q+(r+s)) := by
  obtain ⟨hi,he,hn,hm,hT,hU,hW,hY⟩ := h
  rw [deletion G hi,filter_nbr,he,hT,hp,sum_insert hn,sum_pair hm,hU,hq,hW,hr,hY,hs]

end InterlacingAndEntropy.Matching
