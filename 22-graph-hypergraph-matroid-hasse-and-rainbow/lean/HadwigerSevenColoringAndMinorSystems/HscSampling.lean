module

public import HadwigerSevenColoringAndMinorSystems.HscCuts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace HadwigerSevenColoringAndMinorSystems

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem box_limit (S : Finset V) (P : Fin 4 → Prop) [DecidablePred P]
    (U : Finset (V → Fin 4)) (ok : ∀ c ∈ U, ∀ v ∈ S, P (c v)) :
    4^S.card * U.card ≤ Fintype.card {x // P x} ^ S.card * 4^Fintype.card V := by
  classical
  let A (i : V) := {x : Fin 4 // i ∈ S → P x}
  let f : ↥U → (i : V) → A i := fun c v => ⟨c.val v, ok c.val c.property v⟩
  have inj : Function.Injective f := by
    intro c d eq
    exact Subtype.ext (funext fun v => congrArg Subtype.val (congrFun eq v))
  have b := Fintype.card_le_of_injective f inj
  have per : ∀ i : V, Fintype.card (A i) =
      if i ∈ S then Fintype.card {x // P x} else 4 := by
    intro i
    by_cases hi : i ∈ S <;> simp [A, hi]
  rw [Fintype.card_coe, Fintype.card_pi] at b
  simp_rw [per] at b
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const] at b
  have c : Finset.univ.filter (fun i => i ∉ S) = Sᶜ := by ext; simp
  rw [c,Finset.card_compl, Finset.filter_mem_eq_inter,Finset.univ_inter] at b
  apply (Nat.mul_le_mul_left (4^S.card) b).trans
  rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (Finset.card_le_univ _)]

theorem small_sample [DecidableRel G.Adj] (floor : ∀ x, 6 ≤ (near G Finset.univ x).card) :
    ∃ s : Finset V, Dominates G s ∧ 16384*s.card ≤ 6283*Fintype.card V := by
  classical
  let B := fun x => insert x (near G Finset.univ x)
  let need (c : V → Fin 4) (x : V) := c x = 0 ∨ ∀ y ∈ B x, c y ≠ 0
  let D (c : V → Fin 4) := Finset.univ.filter (need c)
  have loc : ∀ x : V, 16384*(∑ c : V → Fin 4, if need c x then 1 else 0) ≤
      6283*4^Fintype.card V := by
    intro x
    have sz : 7 ≤ (B x).card := by
      have out : x ∉ near G Finset.univ x := fun h => (near_mem.mp h).2.ne rfl
      unfold B
      rw [Finset.card_insert_of_notMem out]
      exact Nat.succ_le_succ (floor x)
    obtain ⟨R,sub,num⟩ := Finset.exists_subset_card_eq sz
    let U := Finset.univ.filter fun c : V → Fin 4 => c x = 0
    let W := Finset.univ.filter fun c : V → Fin 4 => ∀ y ∈ B x, c y ≠ 0
    have a := box_limit {x} (fun y => y = 0) U (by
      intro c hc y hy
      rw [Finset.mem_singleton.mp hy]
      exact (Finset.mem_filter.mp hc).2)
    have b := box_limit R (fun y => y ≠ 0) W
      (fun _ hc _ hy => (Finset.mem_filter.mp hc).2 _ (sub hy))
    erw [Finset.card_singleton, show Fintype.card {x : Fin 4 // x = 0} = 1 by decide] at a
    erw [num, show Fintype.card {x : Fin 4 // x ≠ 0} = 3 by decide] at b
    have eq : Finset.univ.filter (fun c => need c x) = U ∪ W := by
      ext; simp [need,U,W]
    rw [← Finset.card_filter, eq]
    have := Finset.card_union_le U W
    omega
  have total := Finset.sum_le_sum (s := Finset.univ) fun x _ => loc x
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_const,Finset.card_univ,smul_eq_mul] at total
  have goal : ∑ c : V → Fin 4, 16384*(D c).card ≤ ∑ _c : V → Fin 4, 6283*Fintype.card V := by
    rw [← Finset.mul_sum,Finset.sum_const, Finset.card_univ,smul_eq_mul,
      Fintype.card_fun,Fintype.card_fin]
    simp only [D,Finset.card_filter]
    convert total using 1
    ac_rfl
  obtain ⟨c,_,hc⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty goal
  refine ⟨D c, ?_, hc⟩
  intro x
  by_cases h : need c x
  · exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,.inl rfl⟩
  unfold need at h
  push Not at h
  obtain ⟨_,y,hy,cy⟩ := h
  refine ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inl cy⟩,?_⟩
  exact (Finset.mem_insert.mp hy).imp id fun e => (near_mem.mp e).2.symm

end HadwigerSevenColoringAndMinorSystems
