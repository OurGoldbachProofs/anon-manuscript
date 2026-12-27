import Mathlib
import ErdosGyarfasPowerOfTwoCycles.EgpTemplates

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ErdosGyarfasPowerOfTwoCycles

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {S : Finset (Equiv.Perm α)} {f g : Equiv.Perm α}

abbrev Early (S : Finset (Equiv.Perm α)) : Prop :=
  HasCycle (SimpleGraph.mulCayley (S : Set (Equiv.Perm α))) 4 ∨ HasCycle (SimpleGraph.mulCayley (S : Set (Equiv.Perm α))) 8

theorem intersectMoves (h0 : 1 ∉ S) (no : ¬ Early S) (hf : f ∈ S) (hg : g ∈ S)
    (ne : f ≠ g) (ni : f⁻¹ ≠ g) : ∃ a ∈ f.support, a ∈ g.support := by
  apply Finset.not_disjoint_iff.mp
  intro hd
  exact no (Or.inl (caySquare hf hg (fun e => h0 (e ▸ hf)) (fun e => h0 (e ▸ hg))
    ne (fun e => ni (mul_eq_one_iff_inv_eq.mp e))
    (Or.inl (Equiv.Perm.disjoint_iff_disjoint_support.mpr hd).commute.eq)))

theorem swapAt (sf : f.IsSwap) {a : α} (ha : a ∈ f.support) :
    ∃ b, a ≠ b ∧ f = Equiv.swap a b := by
  obtain ⟨x,y,h,rfl⟩ := sf
  rw [Equiv.Perm.support_swap h,Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨_,h,rfl⟩
  · exact ⟨_,h.symm,Equiv.swap_comm _ _⟩

omit [Fintype α] in
theorem swapSelf (sf : f.IsSwap) : f⁻¹ = f := by
  obtain ⟨x,y,_,rfl⟩ := sf
  exact Equiv.swap_inv _ _

theorem allSwaps (h0 : 1 ∉ S) (size : 3 ≤ S.card)
    (moves : ∀ x ∈ S, Equiv.Perm.IsSwap x) : Early S := by
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := Finset.two_lt_card.mp size
  by_contra no
  have meet (u v : Equiv.Perm α) (hu : u ∈ S) (hv : v ∈ S) (ne : u ≠ v) :=
    intersectMoves h0 no hu hv ne (by rw [swapSelf (moves _ hu)]; exact ne)
  obtain ⟨a,ax,ay⟩ := meet x y hx hy xy
  obtain ⟨b,ab,rfl⟩ := swapAt (moves _ hx) ax
  obtain ⟨c,ac,rfl⟩ := swapAt (moves _ hy) ay
  have bc : b ≠ c := by rintro rfl; exact xy rfl
  apply no
  by_cases az : a ∈ z.support
  · obtain ⟨d,ad,rfl⟩ := swapAt (moves _ hz) az
    have bd : b ≠ d := by rintro rfl; exact xz rfl
    have cd : c ≠ d := by rintro rfl; exact yz rfl
    exact Or.inr (starSwaps (a := a) (b := b) (c := c) (d := d)
      (by simp [ab,ac,ad,bc,bd,cd]) hx hy hz)
  · obtain ⟨u,hu,uz⟩ := meet _ _ hx hz xz
    obtain ⟨w,hw,wz⟩ := meet _ _ hy hz yz
    rw [Equiv.Perm.support_swap ab,Finset.mem_insert,Finset.mem_singleton] at hu
    rw [Equiv.Perm.support_swap ac,Finset.mem_insert,Finset.mem_singleton] at hw
    have ub := hu.resolve_left (by rintro rfl; contradiction)
    have wc := hw.resolve_left (by rintro rfl; contradiction)
    subst u w
    obtain ⟨d,bd,rfl⟩ := swapAt (moves _ hz) uz
    rw [Equiv.Perm.support_swap bd,Finset.mem_insert,Finset.mem_singleton] at wz
    obtain rfl := wz.resolve_left bc.symm
    exact Or.inl (triSwaps (a := a) (b := b) (c := c) (by simp [ab,ac,bc]) hx hy hz)

theorem swapTurn (h0 : 1 ∉ S) (sym : ∀ u ∈ S, u⁻¹ ∈ S)
    (hf : f ∈ S) (hg : g ∈ S) (sf : f.IsSwap) (tg : g.IsThreeCycle)
    (ne : f ≠ g) : Early S := by
  by_contra no
  obtain ⟨a,af,ag⟩ := intersectMoves h0 no hf hg ne (by rw [swapSelf sf]; exact ne)
  obtain ⟨b,ab,rfl⟩ := swapAt sf af
  let c := g a
  let d := g c
  have nd : [a,c,d].Nodup := tg.nodup_iff_mem_support.mpr ag
  have t : turn a c d ∈ S := (show g = turn a c d from tg.eq_swap_mul_swap_iff_mem_support.mpr ag) ▸ hg
  have r : turn a d c ∈ S := (turnReverse nd) ▸ sym _ t
  apply no
  by_cases h : b = c
  · rw [h] at hf
    exact Or.inl (mixedTwo nd hf t)
  by_cases k : b = d
  · rw [k] at hf
    exact Or.inl (mixedTwo (a := a) (b := d) (c := c) (by simp at nd ⊢; grind) hf r)
  exact Or.inr (mixedOne (a := a) (b := c) (c := d) (d := b)
    (by simp at nd ⊢; grind) hf t)

theorem turnPair (h0 : 1 ∉ S) (sym : ∀ u ∈ S, u⁻¹ ∈ S)
    (hf : f ∈ S) (hg : g ∈ S) (tf : f.IsThreeCycle) (tg : g.IsThreeCycle)
    (ne : f ≠ g) (ni : f⁻¹ ≠ g) : Early S := by
  by_contra no
  obtain ⟨a,af,ag⟩ := intersectMoves h0 no hf hg ne ni
  let b := f a
  let c := f b
  let d := g a
  let e := g d
  have u : [a,b,c].Nodup := tf.nodup_iff_mem_support.mpr af
  have v : [a,d,e].Nodup := tg.nodup_iff_mem_support.mpr ag
  have fe : f = turn a b c := tf.eq_swap_mul_swap_iff_mem_support.mpr af
  have ge : g = turn a d e := tg.eq_swap_mul_swap_iff_mem_support.mpr ag
  have t : turn a b c ∈ S := fe ▸ hf
  have r : turn a c b ∈ S := (turnReverse u) ▸ sym _ t
  have p : turn a d e ∈ S := ge ▸ hg
  have q : turn a e d ∈ S := (turnReverse v) ▸ sym _ p
  rw [fe,ge] at ne
  rw [fe,ge,turnReverse u] at ni
  simp at u v
  apply no
  by_cases bd : b = d
  · rw [← bd] at p
    exact Or.inl (turnsTwo (a := a) (b := b) (c := c) (d := e)
      (by simp; grind) t p)
  by_cases be : b = e
  · rw [← be] at q
    exact Or.inl (turnsTwo (a := a) (b := b) (c := c) (d := d)
      (by simp; grind) t q)
  by_cases cd : c = d
  · rw [← cd] at p
    exact Or.inl (turnsTwo (a := a) (b := c) (c := b) (d := e)
      (by simp; grind) r p)
  by_cases ce : c = e
  · rw [← ce] at q
    exact Or.inl (turnsTwo (a := a) (b := c) (c := b) (d := d)
      (by simp; grind) r q)
  exact Or.inr (turnsOne (a := a) (b := b) (c := c) (d := d) (e := e)
    (by simp; grind) t p)

theorem smallMoves (h0 : 1 ∉ S) (size : 3 ≤ S.card) (sym : ∀ u ∈ S, u⁻¹ ∈ S)
    (moves : ∀ u ∈ S, u.IsSwap ∨ u.IsThreeCycle) : Early S := by
  by_cases h : ∀ u ∈ S, Equiv.Perm.IsSwap u
  · exact allSwaps h0 size h
  push Not at h
  obtain ⟨g,hg,ng⟩ := h
  have tg := (moves g hg).resolve_left ng
  have ex : ∃ f ∈ S, f ≠ g ∧ f ≠ g⁻¹ := by
    by_contra! he
    have sub : S ⊆ {g,g⁻¹} := by
      intro f hf
      simp
      exact or_iff_not_imp_left.mpr (he f hf)
    have := (Finset.card_le_card sub).trans Finset.card_le_two
    omega
  obtain ⟨f,hf,ne,ni⟩ := ex
  rcases moves _ hf with sf | tf
  · exact swapTurn h0 sym hf hg sf tg ne
  · exact turnPair h0 sym hf hg tf tg ne (fun e => ni (inv_eq_iff_eq_inv.mp e))

theorem permutationSubgroup {M : Type*} [Group M] (φ : M →* Equiv.Perm α)
    (hi : Function.Injective φ) (T : Finset M) (h0 : 1 ∉ T) (size : 3 ≤ T.card)
    (sym : ∀ u ∈ T, u⁻¹ ∈ T) (moves : ∀ u ∈ T, (φ u).IsSwap ∨ (φ u).IsThreeCycle) :
    HasCycle (SimpleGraph.mulCayley (T : Set M)) 4 ∨
    HasCycle (SimpleGraph.mulCayley (T : Set M)) 8 := by
  have z : 1 ∉ T.image φ := by
    intro h
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp h
    exact h0 ((hi (he.trans (map_one φ).symm)) ▸ hu)
  have w := smallMoves z (by rwa [Finset.card_image_of_injective _ hi]) (by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    rw [← map_inv]
    exact Finset.mem_image_of_mem _ (sym u hu)) (by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    exact moves _ hu)
  unfold Early at w
  rw [Finset.coe_image] at w
  exact w.imp (cayReflect φ hi _) (cayReflect φ hi _)

end ErdosGyarfasPowerOfTwoCycles

#print axioms ErdosGyarfasPowerOfTwoCycles.intersectMoves
#print axioms ErdosGyarfasPowerOfTwoCycles.swapAt
#print axioms ErdosGyarfasPowerOfTwoCycles.swapSelf
#print axioms ErdosGyarfasPowerOfTwoCycles.allSwaps
#print axioms ErdosGyarfasPowerOfTwoCycles.swapTurn
#print axioms ErdosGyarfasPowerOfTwoCycles.turnPair
#print axioms ErdosGyarfasPowerOfTwoCycles.smallMoves
#print axioms ErdosGyarfasPowerOfTwoCycles.permutationSubgroup
