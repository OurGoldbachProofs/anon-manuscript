import TuzaTriangleTransversal.TttCorners

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {V : Type} [DecidableEq V] [Fintype V]

def Active (v : Quad V) (χ : V → Bool) : Prop :=
  let (a,b,x,y) := v
  χ x = χ y ∧ ¬ (χ a = χ x ∧ χ b = χ x)

noncomputable instance activeDec (v : Quad V) (χ : V → Bool) : Decidable (Active v χ) :=
  Classical.propDecidable _

omit [Fintype V] in
theorem bisect (S : Finset (V → Bool)) (a x : V) (hx : x ≠ a)
    (hs : ∀ χ, χ ∈ S ↔ flipAt a χ ∈ S) :
    2 * (S.filter (fun χ => χ a = χ x)).card = S.card := by
  let σ : (V → Bool) ≃ (V → Bool) := ⟨flipAt a,flipAt a,flip_flip a,flip_flip a⟩
  have eq : (S.filter (fun χ => χ a = χ x)).card =
      (S.filter (fun χ => ¬ χ a = χ x)).card := by
    apply Finset.card_equiv σ
    intro χ
    simp only [Finset.mem_filter,show σ χ = flipAt a χ from rfl,← hs χ]
    simp [flipAt,hx]
  have h := Finset.card_filter_add_card_filter_not (s := S) (fun χ => χ a = χ x)
  rwa [← eq,← two_mul] at h

theorem three_eighths (v : Quad V) (hv : Valid v) :
    8 * (Finset.univ.filter (Active v)).card = 3 * Fintype.card (V → Bool) := by
  rcases v with ⟨a,b,x,y⟩
  obtain ⟨hab,hax,hay,hbx,hby,hxy⟩ := hv
  let S := Finset.univ.filter (fun χ : V → Bool => χ x = χ y)
  let R := S.filter (fun χ => χ a = χ x)
  let T := R.filter (fun χ => χ b = χ x)
  have hs : 2*S.card = Fintype.card (V → Bool) := by
    rw [← Finset.card_univ]
    exact bisect _ x y hxy.symm (by simp)
  have hr : 2*R.card = S.card := bisect S a x hax.symm (by simp [S,flipAt,hax.symm,hay.symm])
  have ht : 2*T.card = R.card :=
    bisect R b x hbx.symm (by simp [R,S,flipAt,hbx.symm,hby.symm,hab])
  have eq : Finset.univ.filter (Active (a,b,x,y)) = S \ T := by
    ext χ
    simp only [Active,S,T,R,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ]
    tauto
  have sub : T ⊆ S := (Finset.filter_subset ..).trans (Finset.filter_subset ..)
  have := Finset.card_sdiff_add_card_eq_card sub
  rw [eq]
  omega

variable {H F : Family (Edge V)} {B W R : Finset (Edge V)} {T : Finset (Quad V)}

omit [Fintype V] in
theorem turn_active {v : Quad V} (hv : BlueSides v B) (χ : V → Bool)
    {t : Finset (Edge V)} (ht : Turn v t) (h : ∀ e ∈ t, e ∈ B → ¬ same χ e) : Active v χ := by
  rcases v with ⟨a,b,x,y⟩
  obtain ⟨hax,hay,hbx,hby⟩ := hv
  change t = face a x y ∨ t = face b x y at ht
  change χ x = χ y ∧ ¬ (χ a = χ x ∧ χ b = χ x)
  rcases ht with rfl|rfl
  · have hx : χ a ≠ χ x := h _ (by simp [face]) hax
    have hy : χ a ≠ χ y := h _ (by simp [face]) hay
    cases e : χ a <;> cases f : χ x <;> cases g : χ y <;> grind
  · have hx : χ b ≠ χ x := h _ (by simp [face]) hbx
    have hy : χ b ≠ χ y := h _ (by simp [face]) hby
    cases e : χ b <;> cases f : χ x <;> cases g : χ y <;> grind

theorem random_turns (hh : Triangles H) (h : ∀ t ∈ H, 2 ≤ (t ∩ B).card)
    (hB : 0 < B.card) (sw : W ⊆ B) (dr : Disjoint R B) (hv : ∀ v ∈ T, Valid v ∧ BlueSides v B)
    (hs : ∀ t ∈ twos H B, Disjoint t W → Disjoint t R → ∃ v ∈ T, Turn v t) :
    8*tau H < 4*B.card + 4*W.card + 4*R.card + 3*T.card := by
  classical
  let A := ((B \ W) ∪ R) ∩ supp H
  let L : Finset (V → Bool) := Finset.univ
  let C := fun χ => A.filter (same χ)
  let D := fun χ => T.filter (fun v => Active v χ)
  have bound : ∀ χ, tau H ≤ W.card + (C χ).card + (D χ).card := by
    intro χ
    have hit : Hits (W ∪ C χ ∪ (D χ).image opposite) H := by
      intro t ht hd
      rw [Finset.disjoint_union_right,Finset.disjoint_union_right] at hd
      have no : ∀ e ∈ t, e ∈ B ∨ e ∈ R → ¬ same χ e := by
        intro e he ha ha'
        have hm : e ∈ (B \ W) ∪ R := ha.elim (fun b => Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨b,fun k => Finset.disjoint_left.mp hd.1.1 he k⟩))
          (Finset.mem_union_right _)
        exact Finset.disjoint_left.mp hd.1.2 he
          (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hm,part_supp ht he⟩,ha'⟩)
      have hex : ∃ e ∈ t, same χ e := by
        obtain ⟨x,y,z,_,_,_,rfl⟩ := hh t ht
        by_cases hxy : χ x = χ y
        · exact ⟨s(x,y),by simp [face],hxy⟩
        by_cases hxz : χ x = χ z
        · exact ⟨s(x,z),by simp [face],hxz⟩
        refine ⟨s(y,z),by simp [face],?_⟩
        rw [same_mk]
        cases ex : χ x <;> cases ey : χ y <;> cases ez : χ z <;> grind
      obtain ⟨e,he,sm⟩ := hex
      have eb : e ∉ B := fun k => no e he (Or.inl k) sm
      have er : e ∉ R := fun k => no e he (Or.inr k) sm
      have hcount := Finset.card_sdiff_add_card_inter t B
      rw [(hh t ht).size] at hcount
      have hm := Finset.mem_sdiff.mpr ⟨he,eb⟩
      have := Finset.card_pos.mpr ⟨e,hm⟩
      have := h t ht
      have hr : Disjoint t R := by
        refine Finset.disjoint_left.mpr fun f hf hf' => ?_
        by_cases k : f ∈ B
        · exact Finset.disjoint_left.mp dr hf' k
        have eq := Finset.card_le_one.mp (show (t \ B).card ≤ 1 by omega)
          f (Finset.mem_sdiff.mpr ⟨hf,k⟩) e hm
        exact er (eq ▸ hf')
      obtain ⟨v,vT,vt⟩ := hs _ (Finset.mem_filter.mpr ⟨ht,by omega⟩) hd.1.1 hr
      have act := turn_active (hv _ vT).2 χ vt (fun x hx hb => no _ hx (Or.inl hb))
      exact Finset.disjoint_left.mp hd.2 vt.hits (Finset.mem_image_of_mem opposite
        (Finset.mem_filter.mpr ⟨vT,act⟩))
    exact (cover_le hit).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add (Finset.card_union_le ..) Finset.card_image_le))
  have sumC : ∑ χ ∈ L, 8*(C χ).card = L.card * (4*A.card) := by
    simp only [C,Finset.card_filter,Finset.mul_sum]
    rw [Finset.sum_comm,← Nat.mul_assoc,Nat.mul_comm (L.card*4)]
    apply Finset.sum_const_nat
    intro e he
    rw [← Finset.mul_sum, ← Finset.card_filter]
    have hh' := half e (hh.clean e (Finset.mem_inter.mp he).2)
    unfold L
    rw [Finset.card_univ]
    omega
  have sumD : ∑ χ ∈ L, 8*(D χ).card = L.card * (3*T.card) := by
    simp only [D,Finset.card_filter,Finset.mul_sum]
    rw [Finset.sum_comm,← Nat.mul_assoc,Nat.mul_comm (L.card*3)]
    apply Finset.sum_const_nat
    intro v hv'
    rw [← Finset.mul_sum, ← Finset.card_filter,Nat.mul_comm L.card]
    simpa only [L,Finset.card_univ] using three_eighths v (hv _ hv').1
  have hpos : 0 < L.card := Finset.card_pos.mpr ⟨fun _ => false,Finset.mem_univ _⟩
  have weak : ∀ χ ∈ L, 8*tau H ≤ 8*W.card + 8*(C χ).card + 8*(D χ).card := by
    intro χ _
    have := bound χ
    omega
  have hi := Finset.sum_le_sum weak
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sumC,sumD,Finset.sum_const,
    Finset.sum_const,smul_eq_mul,smul_eq_mul,← Nat.mul_add,← Nat.mul_add] at hi
  have hbase := Nat.le_of_mul_le_mul_left hi hpos
  by_cases lt : W.card + A.card < B.card
  · omega
  obtain ⟨e,he⟩ := Finset.card_pos.mp hB
  have hit : Hits (B.erase e) H := by
    intro t ht hd
    have sub : t ∩ B ⊆ {e} := by
      intro x hx
      obtain ⟨xt,xb⟩ := Finset.mem_inter.mp hx
      apply Finset.mem_singleton.mpr
      by_contra hn
      exact Finset.disjoint_left.mp hd xt (Finset.mem_erase.mpr ⟨hn,xb⟩)
    have := Finset.card_le_card sub
    rw [Finset.card_singleton] at this
    have := h t ht
    omega
  have hsmall := cover_le hit
  rw [Finset.card_erase_of_mem he] at hsmall
  have hz : C (fun _ => false) = A := by
    apply Finset.filter_true_of_mem
    intro i _
    induction i using Sym2.ind with
    | _ x y => exact rfl
  have strict := Finset.sum_lt_sum weak (by
    refine ⟨fun _ => false,Finset.mem_univ _,?_⟩
    rw [hz]
    omega)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sumC,sumD,Finset.sum_const,
    Finset.sum_const,smul_eq_mul,smul_eq_mul,← Nat.mul_add,← Nat.mul_add] at strict
  have hstrict : 8*tau H < 8*W.card + 4*A.card + 3*T.card := by
    by_contra! he'
    exact (not_lt_of_ge (Nat.mul_le_mul_left L.card he')) strict
  have := (Finset.card_le_card (show A ⊆ _ from Finset.inter_subset_left)).trans
    (Finset.card_union_le ..)
  have := Finset.card_sdiff_add_card_eq_card sw
  omega

end TuzaTriangleTransversal
