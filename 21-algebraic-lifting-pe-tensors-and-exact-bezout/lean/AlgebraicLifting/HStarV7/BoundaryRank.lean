import AlgebraicLifting.HStarV7.Pairing

/-! Two lower bounds for the two parts of the numerator. The cap rank
controls the boundary part. Successive stellar insertions control the
remaining part by the number of other interior points. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7

open Ehrhart HStar MixedVolume Finset Polynomial
open scoped Pointwise

open HStar.Cap LogConcave.Fan

variable {d : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    {w : α → Fin d → ℤ} {o : α} (B : Cap (embedZ ∘ w) o) {q : Space (Fin d)}

theorem layer_mass (hq : (start B).direction q) (k : ℕ) :
    (B.layer (tilt (embedZ (w o)) q) k).card ≤ (start B).mass q k := by
  rw [Mesh.mass,layer,card_filter,←sum_finset_coe]
  apply sum_le_sum
  intro x _
  split
  · rename_i hk
    have h := corner_special (B.tile x) ((start B).label x) q (hq.2.2 x)
    rw [B.tile_negatives,hk] at h
    exact h
  exact Nat.zero_le _

theorem rank_mass (hq : (start B).direction q) (hd : B.downward (tilt (embedZ (w o)) q))
    {k : ℕ} (hl : 1 ≤ k) (hu : k < d) :
    Fintype.card α ≤ (start B).mass q k + (d+1) := by
  have ht : B.transverse (tilt (embedZ (w o)) q) :=
    fun x hx i hi => hq.2.2 ⟨x,hx⟩ ⟨i,(B.mem_marks _ _).mpr hi⟩
  obtain ⟨n,rfl⟩ : ∃ n, d = n+2 := ⟨d-2,by omega⟩
  exact (B.count_layer ht hd hl (by omega)).trans (Nat.add_le_add_right (layer_mass B hq k) _)

theorem insert_mass (hq : (start B).direction q) (U : Finset (Fin d → ℤ))
    (hu : ∀ u ∈ U, marked w u ∧ ∀ i, w i ≠ u)
    {k : ℕ} (hl : 1 ≤ k) (hk : k ≤ d) :
    ((start B).selected q).coeff k + U.card ≤ (hStar (poly w)).coeff k := by
  have hw : ∀ u ∈ U, marked w u ∧ (start B).unused u ∧
      vertex u ∈ interior (cone (liftMap (embedZ ∘ w))) := by
    intro u h
    obtain ⟨hm,hn⟩ := hu _ h
    refine ⟨hm,fun x i => hn (i.val.getD o),?_⟩
    rw [vertex,cone_open_slice _ one_pos,one_smul]
    exact hm
  obtain ⟨S,p,hp,he⟩ := (start B).many U hw hq hl (by rwa [Fintype.card_fin])
  rw [Mesh.selected_coeff]
  exact le_trans (by exact_mod_cast he) (S.mass_le B.centre_mem hp k)

structure Estimates (d : ℕ) (h a : ℝ[X]) (m : ℕ) : Prop where
  deg : h.natDegree ≤ d
  first : h.coeff 0 = 1
  last : h.coeff d = (m : ℝ) + 1
  integral : ∀ i, ∃ n : ℕ, h.coeff i = n
  degA : a.natDegree ≤ d
  integralA : ∀ i, ∃ n : ℕ, a.coeff i = n
  reversal : ∀ i ≤ d+1, ((X-1) * a + h).coeff i = h.coeff (d+1-i)
  lower : (m : ℝ) + 1 ≤ h.coeff 1
  rank : ∀ k, 1 ≤ k → k < d → h.coeff 1 ≤ a.coeff k + m
  insertions : ∀ k, 1 ≤ k → k ≤ d → a.coeff k + m ≤ h.coeff k

theorem boundary_estimates [Nonempty (Fin d)] {P : Set (Fin d → ℝ)}
    (hp : IntegralHull P) (hi : 0 < count (interior P) 1) :
    ∃ a, Estimates d (hStar P) a (count (interior P) 1 - 1) := by
  classical
  obtain ⟨β,_,v,b,U,hv,he,hc,hu,hm,hn⟩ := central_points hp hi
  have ho : embedZ (v b) ∈ interior P := he.symm ▸ (hc b).mpr rfl
  have hcv : Convex ℝ P := by obtain ⟨_,_,rfl⟩ := hp; exact convex_convexHull _ _
  have hdim : dim P = d := (full_dim hcv ⟨_,ho⟩).trans (Fintype.card_fin _)
  have hne := (show (interior P).Nonempty from ⟨_,ho⟩).mono interior_subset
  have htop : (hStar P).coeff d = count (interior P) 1 := by
    have he' := (ambient hp ⟨_,ho⟩).1.reflection 1 (Nat.le_add_left _ _)
    simpa [openSeries,PowerSeries.coeff_one_mul,hdim] using he'.symm
  obtain ⟨D⟩ := Cap.nonempty (o := b) hv ((hc b).mpr rfl)
  obtain ⟨q,hd,hq,hr⟩ := selected_reversal D hc
  have hsum := grid_boundary_card hp hne
  have hdg := HStar.degree P
  rw [hdim] at hdg hsum
  rw [←hm,Nat.add_sub_cancel]
  refine ⟨(start D).selected q,hdg,HStar.coeff_zero hp hne,?_,(relative hp hne).integral,?_,
    fun k => ⟨_,Mesh.selected_coeff _ _ _⟩,by rw [he]; exact hr,?_,?_,?_⟩
  · rw [htop,←hm,Nat.cast_add,Nat.cast_one]
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    have e := (start D).mass_le D.centre_mem hd i
    unfold poly at he
    rw [←he,coeff_eq_zero_of_natDegree_lt (hdg.trans_lt hi)] at e
    rw [Mesh.selected_coeff]
    exact le_antisymm e (Nat.cast_nonneg _)
  · rw [HStar.coeff_one hp hne,hdim,le_sub_iff_add_le]
    exact_mod_cast (show U.card + 1 + (d+1) ≤ count P 1 by omega)
  · intro k hl hk
    have h := rank_mass D hd hq hl hk
    rw [HStar.coeff_one hp hne,hdim,Mesh.selected_coeff,sub_le_iff_le_add]
    exact_mod_cast (show count P 1 ≤ (start D).mass q k + U.card + (d+1) by omega)
  intro k hl hk
  rw [he]
  exact insert_mass D hd U hu hl hk

end AlgebraicLifting.HStarV7
