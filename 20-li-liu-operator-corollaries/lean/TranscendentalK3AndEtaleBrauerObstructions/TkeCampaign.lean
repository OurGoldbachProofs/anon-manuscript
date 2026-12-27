import TranscendentalK3AndEtaleBrauerObstructions.TkeSmooth
import TranscendentalK3AndEtaleBrauerObstructions.TkeCompanion
import TranscendentalK3AndEtaleBrauerObstructions.TkeTrees

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Family
open Surface Certificates

def Certified (L : List ℕ) : Prop :=
  Factors L ∧ L.Nodup ∧ Pencil.Smooth L.prod ∧ Total L.prod ℝ ∧
  (∀ p : ℕ, ∀ [Fact p.Prime], Total L.prod ℚ_[p]) ∧
  (Total L.prod ℚ ↔ Even L.length) ∧
  (∑ p ∈ L.toFinset, (if p ∈ L then (1/2:ℚ) else 0)) = (L.length:ℚ)/2 ∧
  (Odd L.length → ¬ ∃ a, AdelicInvariants L.prod a ∧
      ((∑ p ∈ L.toFinset, a p : ℚ) : AddCircle (1:ℚ)) = 0)

theorem certify {L : List ℕ} (f : Factors L) (nd : L.Nodup) : Certified L := by
  refine ⟨f,nd,Pencil.smooth f,(locals f).1,(locals f).2,parity f nd,?_,fun o =>
    (brauer_manin f nd o).2⟩
  calc
    _ = ∑ _ ∈ L.toFinset, (1/2:ℚ) :=
      Finset.sum_congr rfl fun _ h => ite_eq_left (List.mem_toFinset.mp h)
    _ = _ := by rw [Finset.sum_const,List.toFinset_card_of_nodup nd,nsmul_eq_mul]; ring

theorem shortWindow {k X H : ℕ} (room : Window.Room k X H) (bound : Window.Endpoints 5 X H) :
    ∃ L, List.length L = k ∧ (∀ p ∈ L, X < p ∧ p ≤ X+H) ∧ Certified L := by
  obtain ⟨L,hl,nd,h⟩ := Window.select_five room bound
  exact ⟨L,hl,fun p hp => (h p hp).2.2,
    certify (fun p hp => ⟨(h p hp).1,(h p hp).2.1⟩) nd⟩

def small : List ℕ := [5,13,29,37,53]
def large : List ℕ :=
  [1152921504606847189,1152921504606847229,1152921504606847253,
   1152921504606847301,1152921504606847309]

def Row (L : List ℕ) (X H : ℕ) : Prop :=
  L.length = 5 ∧ L.Nodup ∧ (∀ p ∈ L, p.Prime) ∧
    ∀ p ∈ L, p%8=5 ∧ X < p ∧ p ≤ X+H

theorem smallRow : Row small 0 53 := by
  refine ⟨rfl,by decide,?_,?_⟩
  · simp only [small,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
    exact ⟨lucas_5,lucas_13,lucas_29,lucas_37,lucas_53⟩
  · simp only [small,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
    decide +kernel

theorem largeRow : Row large (2^60) 333 := by
  refine ⟨rfl,by decide,?_,?_⟩
  · simp only [large,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
    exact ⟨lucas_1152921504606847189,lucas_1152921504606847229,lucas_1152921504606847253,
      lucas_1152921504606847301,lucas_1152921504606847309⟩
  · simp only [large,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
    decide +kernel

theorem prefixes {L : List ℕ} {X H k : ℕ} (h : Row L X H) (hk : k ≤ 5) :
    (L.take k).length=k ∧ (∀ p ∈ L.take k, X < p ∧ p ≤ X+H) ∧ Certified (L.take k) := by
  obtain ⟨l,n,a,b⟩ := h
  have sub := List.take_subset k L
  exact ⟨by rw [List.length_take,l,min_eq_left hk],fun p hp => (b p (sub hp)).2,
    certify (fun p hp => ⟨a p (sub hp),(b p (sub hp)).1⟩) (n.take)⟩

theorem both (k : ℕ) (hk : k ≤ 5) :
    Certified (small.take k) ∧ Certified (large.take k) :=
  ⟨(prefixes smallRow hk).2.2,(prefixes largeRow hk).2.2⟩

end Family
end TranscendentalK3AndEtaleBrauerObstructions
