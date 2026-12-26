import TwistCompatibility.Genus2.MumfordV6.Shape
import TwistCompatibility.Genus2.PadicGeneral.Sextic

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Tree

open PadicGeneral PadicGeneral.Mumford Elliptic.Odd Module
local notation "F" => ZMod 2
local notation "I" => Fin 5

variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d x : ℚ_[p]} {z : Five}

theorem rank_transport (S T : Submodule F Five) (f : Five →ₗ[F] Five)
    (hf : Function.Injective f) (h : ∀ z ∈ S, f z ∈ T) :
    finrank F S ≤ finrank F T := by
  let g := f.comp S.subtype
  have hg : Function.Injective g := hf.comp S.subtype_injective
  rw [← LinearMap.finrank_range_of_inj hg]
  apply Submodule.finrank_mono
  rintro _ ⟨a,rfl⟩
  exact h a a.property

theorem rank_perm (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) (e : Equiv.Perm (Fin 5)) :
    finrank F (image (r ∘ e) d) ≤ finrank F (image r d) := by
  let f : Five →ₗ[F] Five :=
    { toFun := fun z => z ∘ e.symm
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine rank_transport _ _ f ?_ (fun _ => perm_mem e)
  intro a b he
  change a ∘ e.symm = b ∘ e.symm at he
  exact funext fun i => by simpa using congrFun he (e i)

/-- In the five-coordinate realization, interchanging a branch point
with infinity adds the pivot entry at each of the four other positions. -/
def swap (a : Fin 5) : Five →ₗ[F] Five where
  toFun z i := if i = a then z i else z i + z a
  map_add' z w := by
    funext i
    by_cases h : i = a
    · simp [h]
    simp [h,add_add_add_comm]
  map_smul' c z := by
    funext i
    by_cases h : i = a
    · simp [h]
    simp [h,smul_add]

theorem swap_pivot (a : Fin 5) (z : Five) : swap a z a = z a := ite_eq_left rfl

theorem swap_other {a i : Fin 5} (h : i ≠ a) (z : Five) :
    swap a z i = z i + z a := ite_eq_right h

theorem swap_inj (a : Fin 5) : Function.Injective (swap a) := by
  have hi : Function.Involutive (swap a) := by
    intro z
    funext i
    by_cases h : i = a
    · rw [h,swap_pivot,swap_pivot]
    rw [swap_other h,swap_other h,swap_pivot,add_assoc,twice,add_zero]
  exact hi.injective

theorem erase_four (a : Fin 5) (c : Elliptic.Odd.Class) :
    ∑ _ ∈ Finset.univ.erase a, c = 0 := by
  rw [Finset.sum_const,show (Finset.univ.erase a).card = 4 by simp,
    show 4 = (2:ℕ)+2 from rfl,add_smul,two_smul,twice]

theorem swap_sum (a : Fin 5) (z : Five) : ∑ i, swap a z i = ∑ i, z i := by
  rw [← Finset.add_sum_erase _ (swap a z) (Finset.mem_univ a),
    ← Finset.add_sum_erase _ z (Finset.mem_univ a),swap_pivot,
    Finset.sum_congr rfl (fun i (hi : i ∈ Finset.univ.erase a) =>
      swap_other (Finset.mem_erase.mp hi).1 z),Finset.sum_add_distrib,erase_four,add_zero]

def invert (r : Fin 5 → ℚ_[p]) (a : Fin 5) (i : Fin 5) := (r i-r a)⁻¹

theorem invert_inj (hr : Function.Injective r) (a : Fin 5) : Function.Injective (invert r a) :=
  fun _ _ h => hr (sub_left_inj.mp (inv_injective h))

theorem invert_zero (r : Fin 5 → ℚ_[p]) (a : Fin 5) : invert r a a = 0 := by
  rw [invert,sub_self,inv_zero]

theorem pivot_value (hr : Function.Injective r) (d : ℚ_[p]) (a : Fin 5) :
    kummer r d (r a) a = cl (gap r a) := by
  rw [kummer,ite_eq_left rfl,Finset.sum_add_distrib,erase_four,zero_add,
    gap,cl_product _ _ (gap_ne hr a)]

theorem invert_origin (hr : Function.Injective r) (hd : d ≠ 0) (a : Fin 5)
    (h : Factors (invert r a) (d*gap r a) 0 z) :
    swap a z = kummer r d (r a) := by
  have ht (i : Fin 5) (hi : i ≠ a) :
      z i = cl d + cl (gap r a) + cl (r a-r i) := by
    have hn := sub_ne_zero.mpr (hr.ne hi)
    rw [h.2 _ (Ne.symm (inv_ne_zero hn)),invert,zero_sub,← inv_neg,neg_sub,
      Sextic.cl_inv (sub_ne_zero.mpr (hr.ne hi.symm)),cl_mul hd (gap_ne hr a)]
  have hz : z a = cl (gap r a) := by
    rw [determined h.1 a,Finset.sum_congr rfl (fun i (hi : i ∈ Finset.univ.erase a) =>
      ht i (Finset.mem_erase.mp hi).1),Finset.sum_add_distrib,erase_four,zero_add,
      gap,cl_product _ _ (gap_ne hr a)]
  funext i
  by_cases hi : i = a
  · rw [hi,swap_pivot,hz,pivot_value hr]
  rw [swap_other hi,ht i hi,hz,kummer,ite_eq_right (hr.ne (Ne.symm hi)),add_right_comm _ (cl (r a-r i)),
    add_assoc (cl d) (cl (gap r a)) (cl (gap r a)),twice,add_zero]

theorem invert_difference (hr : Function.Injective r) {a i : Fin 5} (hi : i ≠ a)
    (hx : x ≠ r a) : (x-r a)⁻¹ - invert r a i = (x-r i)/((x-r a)*(r a-r i)) := by
  have hn := sub_ne_zero.mpr (hr.ne hi)
  have hh := sub_ne_zero.mpr hx
  unfold invert
  rw [← neg_sub (r i) (r a)]
  field_simp
  ring

theorem invert_regular (hr : Function.Injective r) (hd : d ≠ 0) (a : Fin 5)
    (hx : x ≠ r a) (h : Factors (invert r a) (d*gap r a) (x-r a)⁻¹ z) :
    Factors r d x (swap a z + kummer r d (r a)) := by
  have hn := sub_ne_zero.mpr hx
  have ha : z a = cl d + cl (gap r a) + cl (x-r a) := by
    rw [h.2 a (by rw [invert_zero]; exact inv_ne_zero hn),invert_zero,sub_zero,Sextic.cl_inv hn,
      cl_mul hd (gap_ne hr a)]
  refine ⟨?_,?_⟩
  · simp only [Pi.add_apply,Finset.sum_add_distrib,swap_sum,h.1,
      (factors hr hd (root_eq r d a)).1,add_zero]
  intro i he
  rw [Pi.add_apply]
  by_cases hi : i = a
  · rw [hi,swap_pivot,ha,pivot_value hr,add_right_comm _ (cl (x-r a)),add_assoc (cl d) (cl (gap r a)) (cl (gap r a)),twice,add_zero]
  have ht := sub_ne_zero.mpr (hr.ne (Ne.symm hi))
  have hs : (x-r a)⁻¹ ≠ invert r a i := fun hg => he (sub_left_inj.mp (inv_injective hg))
  rw [swap_other hi,ha,h.2 i hs,invert_difference hr hi hx,div_eq_mul_inv,
    cl_mul (sub_ne_zero.mpr he) (inv_ne_zero (mul_ne_zero hn ht)),
    Sextic.cl_inv (mul_ne_zero hn ht),cl_mul hn ht,cl_mul hd (gap_ne hr a),kummer,
    ite_eq_right (hr.ne (Ne.symm hi))]
  generalize cl d = f
  generalize cl (gap r a) = g
  generalize cl (x-r a) = c
  generalize cl (x-r i) = b
  generalize cl (r a-r i) = t
  calc
    _ = ((f+g)+(f+g)) + (c+c) + (t+t) + (f+b) := by ac_rfl
    _ = _ := by simp only [twice,zero_add]

theorem invert_mem (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0) (a : Fin 5)
    (hz : z ∈ image (invert r a) (d*gap r a)) : swap a z ∈ image r d := by
  induction hz using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨u,hu⟩ := (rows_iff hp).mp hb
    have ht := root_mem hr hd a
    by_cases he : u = 0
    · subst u
      rw [invert_origin hr hd a hu]
      exact ht
    have hx : r a+u⁻¹ ≠ r a := by simpa using he
    have h : Factors (invert r a) (d*gap r a) (r a+u⁻¹-r a)⁻¹ b := by
      rwa [add_sub_cancel_left,inv_inv]
    have hn : swap a b + kummer r d (r a) ∈ image r d :=
      Submodule.subset_span ((rows_iff hp).mpr ⟨_,invert_regular hr hd a hx h⟩)
    exact (add_sub_cancel_right _ _ : swap a b + kummer r d (r a) - kummer r d (r a) =
      swap a b) ▸ Submodule.sub_mem _ hn ht
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add b c _ _ hb hc => rw [map_add]; exact Submodule.add_mem _ hb hc
  | smul c b _ hb => rw [map_smul]; exact Submodule.smul_mem _ c hb

theorem rank_invert (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0) (a : Fin 5) :
    finrank F (image (invert r a) (d*gap r a)) ≤ finrank F (image r d) :=
  rank_transport _ _ _ (swap_inj a) (fun _ => invert_mem hp hr hd a)

end TwistCompatibility.Genus2.MumfordV6.Tree
