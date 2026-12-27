import AlonTarsiAndRotaBasisSystems.AtrDriskoRegular
import AlonTarsiAndRotaBasisSystems.AtrBridge

/-!
# Two signs for a regular bipartite graph

A permutation of the port set pairs each output position `(j,k)` to
a unique input position `(i,l)`. Numbering the edges at either end
introduces the fixed sign of this permutation. All occurrences of a
given color form one perfect matching.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Drisko

noncomputable section

variable {n m : ℕ}

abbrev Ports (n m : ℕ) := Equiv.Perm (Fin n × Fin m)
abbrev Palette (n m : ℕ) := Fin n → Equiv.Perm (Fin m)

def neighbors (W : Ports n m) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.image (fun k => (W (j, k)).1)

def Simple (W : Ports n m) : Prop :=
  ∀ j, Function.Injective (fun k => (W (j, k)).1)

variable {W : Ports n m}

theorem Simple.symm (h : Simple W) : Simple W.symm := by
  intro i a b he
  let x := W.symm (i, a)
  let y := W.symm (i, b)
  have hx : W x = (i, a) := W.apply_symm_apply _
  have hy : W y = (i, b) := W.apply_symm_apply _
  change x.1 = y.1 at he
  have hl : x.2 = y.2 := by
    apply h x.1
    change (W x).1 = (W (x.1, y.2)).1
    rw [hx, he]
    exact (congrArg Prod.fst hy).symm
  exact congrArg Prod.snd (hx.symm.trans ((congrArg W (Prod.ext he hl)).trans hy))

theorem Simple.degree (h : Simple W) (j : Fin n) : (neighbors W j).card = m := by
  rw [neighbors, Finset.card_image_of_injective _ (h j), Finset.card_univ, Fintype.card_fin]

theorem neighbors_transpose (W : Ports n m) (i : Fin n) :
    col (neighbors W) i = neighbors W.symm i := by
  ext j
  simp only [col, neighbors, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨(W (j,k)).2, congrArg Prod.fst (W.symm_apply_apply _)⟩
  · rintro ⟨l, rfl⟩
    exact ⟨(W.symm (i,l)).2, congrArg Prod.fst (W.apply_symm_apply _)⟩

/-- Colors carried by the ports at the input side. -/
def readColor (W : Ports n m) (ρ : Palette n m) (i : Fin n) (l : Fin m) :=
  ρ (W.symm (i,l)).1 (W.symm (i,l)).2

def Good (W : Ports n m) (ρ : Palette n m) := ∀ i, Function.Bijective (readColor W ρ i)

def Compatible (W : Ports n m) (ρ : Palette n m) (σ : Palette m n) :=
  ∀ j k, σ (ρ j k) j = (W (j,k)).1

theorem read_port (W : Ports n m) (ρ : Palette n m) (j : Fin n) (k : Fin m) :
    readColor W ρ (W (j,k)).1 (W (j,k)).2 = ρ j k := by
  simp [readColor]

theorem Compatible.inverse {ρ : Palette n m} {σ : Palette m n}
    (h : Compatible W ρ σ) (i : Fin n) (l : Fin m) :
    σ (readColor W ρ i l) (W.symm (i,l)).1 = i := by
  rw [readColor, h]
  simp

theorem Compatible.good {ρ : Palette n m} {σ : Palette m n}
    (h : Compatible W ρ σ) : Good W ρ := by
  intro i
  refine Finite.injective_iff_bijective.mp fun a b he => ?_
  have hj : (W.symm (i,a)).1 = (W.symm (i,b)).1 := by
    apply (σ (readColor W ρ i a)).injective
    rw [h.inverse, he, h.inverse]
  have hk : (W.symm (i,a)).2 = (W.symm (i,b)).2 := by
    unfold readColor at he
    rw [hj] at he
    exact (ρ _).injective he
  exact congrArg Prod.snd (W.symm.injective (Prod.ext hj hk))

theorem Compatible.covers {ρ : Palette n m} {σ : Palette m n}
    (h : Compatible W ρ σ) (j : Fin n) :
    Covers (neighbors W j) (fun c => σ c j) := by
  intro i hi
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
  exact ⟨ρ j k, h j k⟩

theorem Compatible.unique (hs : Simple W) {ρ υ : Palette n m} {σ : Palette m n}
    (h : Compatible W ρ σ) (g : Compatible W υ σ) : ρ = υ := by
  funext j
  refine Equiv.ext fun k => ?_
  have he : k = (υ j).symm (ρ j k) := by
    apply hs j
    dsimp only
    rw [← h, ← g j ((υ j).symm (ρ j k)), (υ j).apply_symm_apply]
  exact (congrArg (υ j) he).trans ((υ j).apply_symm_apply _ ) |>.symm

theorem make_colors (hs : Simple W) {σ : Palette m n}
    (hσ : ∀ j, Covers (neighbors W j) (fun c => σ c j)) :
    ∃ ρ, Compatible W ρ σ := by
  have hb (j : Fin n) : Covers (neighbors W j) (fun k => (W (j,k)).1) := by
    intro i hi
    obtain ⟨k, _, he⟩ := Finset.mem_image.mp hi
    exact ⟨k, he⟩
  choose e he using fun j => (hb j).equiv (hs.degree j)
  choose f hf using fun j => (hσ j).equiv (hs.degree j)
  refine ⟨fun j => (e j).trans (f j).symm, fun j k => ?_⟩
  have ha := congrFun (hf j) ((f j).symm (e j k))
  change (f j ((f j).symm (e j k))).val = _ at ha
  rw [(f j).apply_symm_apply] at ha
  exact ha.symm.trans (congrFun (he j) k)

theorem Good.match_injective {ρ : Palette n m} (h : Good W ρ) (c : Fin m) :
    Function.Injective (fun j => (W (j, (ρ j).symm c)).1) := by
  intro j k he
  let a := W (j, (ρ j).symm c)
  let b := W (k, (ρ k).symm c)
  change a.1 = b.1 at he
  have ha : readColor W ρ a.1 a.2 = c :=
    (read_port _ _ _ _).trans ((ρ j).apply_symm_apply _)
  have hb : readColor W ρ b.1 b.2 = c :=
    (read_port _ _ _ _).trans ((ρ k).apply_symm_apply _)
  rw [he] at ha
  have hl := (h b.1).1 (ha.trans hb.symm)
  exact congrArg Prod.fst (W.injective (Prod.ext he hl))

def matching {ρ : Palette n m} (h : Good W ρ) : Palette m n :=
  fun c => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (h.match_injective c))

theorem match_compatible {ρ : Palette n m} (h : Good W ρ) : Compatible W ρ (matching h) := by
  intro j k
  change (W (j, (ρ j).symm (ρ j k))).1 = _
  rw [(ρ j).symm_apply_apply]

theorem Compatible.fixed {ρ : Palette n m} {σ : Palette m n}
    (h : Compatible W ρ σ) : matching h.good = σ := by
  funext c
  refine Equiv.ext fun j => ?_
  change (W (j, (ρ j).symm c)).1 = _
  rw [← h, (ρ j).apply_symm_apply]

/-- The sign of the permutation of ports gives the orientation change. -/
theorem Compatible.sign {ρ : Palette n m} {σ : Palette m n}
    (h : Compatible W ρ σ) :
    (∏ j, (Equiv.Perm.sign (ρ j) : ℤ)) * (∏ i, Atr.eps (readColor W ρ i)) =
      (Equiv.Perm.sign W : ℤ) * ∏ c, (Equiv.Perm.sign (σ c) : ℤ) := by
  let β : Palette n m := fun i => Equiv.ofBijective _ (h.good i)
  have hh : (Equiv.prodCongrLeft σ : Ports n m) * Equiv.prodCongrRight ρ =
      (Equiv.prodCongrRight β : Ports n m) * W := by
    apply Equiv.ext
    rintro ⟨j,k⟩
    change (σ (ρ j k) j, ρ j k) = ((W (j,k)).1, readColor W ρ (W (j,k)).1 (W (j,k)).2)
    rw [h, read_port]
  have hs := congrArg Equiv.Perm.sign hh
  rw [map_mul, map_mul, Equiv.Perm.sign_prodCongrLeft, Equiv.Perm.sign_prodCongrRight,
    Equiv.Perm.sign_prodCongrRight] at hs
  have hb : (∏ j, Equiv.Perm.sign (ρ j)) * (∏ i, Equiv.Perm.sign (β i)) =
      Equiv.Perm.sign W * ∏ c, Equiv.Perm.sign (σ c) := by
    calc
      _ = (∏ j, Equiv.Perm.sign (ρ j)) *
          ((∏ i, Equiv.Perm.sign (β i)) * Equiv.Perm.sign W) * Equiv.Perm.sign W := by
        rw [mul_assoc, mul_assoc, Int.units_mul_self, mul_one]
      _ = _ := by rw [← hs, mul_left_comm, Int.units_mul_self, mul_one, mul_comm]
  have he (i : Fin n) : Atr.eps (readColor W ρ i) = (Equiv.Perm.sign (β i) : ℤ) :=
    Atr.eps_perm (β i)
  simp_rw [he]
  simpa only [map_mul, map_prod, Units.coeHom_apply] using congrArg (Units.coeHom ℤ) hb

def signed (W : Ports n m) (ρ : Palette n m) : ℤ :=
  (∏ j, (Equiv.Perm.sign (ρ j) : ℤ)) * ∏ i, Atr.eps (readColor W ρ i)

theorem signed_zero {ρ : Palette n m} (h : ¬ Good W ρ) : signed W ρ = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp h
  rw [signed, Finset.prod_eq_zero (f := fun k => Atr.eps (readColor W ρ k)) (Finset.mem_univ i) (Atr.eps_zero hi), mul_zero]

/-- The signed coloring sum equals the ordered matching sum up to orientation. -/
theorem signed_sum (hs : Simple W) :
    (∑ ρ : Palette n m, signed W ρ) =
      (Equiv.Perm.sign W : ℤ) * coversSum m (neighbors W) := by
  classical
  let S := Finset.univ.filter (Good W)
  have he : (∑ ρ ∈ S, signed W ρ) = ∑ ρ, signed W ρ :=
    Finset.sum_subset (Finset.filter_subset _ _) fun _ h hS =>
      signed_zero (fun hg => hS (Finset.mem_filter.mpr ⟨h,hg⟩))
  rw [← he, coversSum, ← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_bij (fun ρ h => matching (show Good W ρ from (Finset.mem_filter.mp h).2))
    ?_ ?_ ?_ ?_
  · intro ρ h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (match_compatible _).covers⟩
  · intro ρ hρ υ hυ heq
    have ha := match_compatible (show Good W ρ from (Finset.mem_filter.mp hρ).2)
    rw [heq] at ha
    exact Compatible.unique hs ha (match_compatible _)
  · intro σ hσ
    obtain ⟨ρ, hr⟩ := make_colors hs (Finset.mem_filter.mp hσ).2
    exact ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.good⟩, hr.fixed⟩
  · intro ρ hρ
    exact (match_compatible ((Finset.mem_filter.mp hρ).2 : Good W ρ)).sign

end

end Atr.Drisko
