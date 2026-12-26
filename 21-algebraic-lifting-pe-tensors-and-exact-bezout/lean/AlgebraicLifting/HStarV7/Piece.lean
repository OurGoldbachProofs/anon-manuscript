import AlgebraicLifting.HStarV7.Special

/-! Coordinate changes for stellar subdivision, including untouched simplices. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7

open Ehrhart HStar MixedVolume Finset Polynomial
open scoped Pointwise

variable {β γ ι : Type} [Fintype β] [Fintype γ] {F : Frame β ι} {G : Frame γ ι}

def vertex (v : ι → ℤ) : Space ι := (1,embedZ v)

theorem reconstruction (F : Frame β ι) (p : Space ι) :
    ∑ i, F.coord p i • vertex (F.vertices i) = p := by
  have h := (F.inverse (F.coord p)).symm.trans (F.coord.symm_apply_apply p)
  apply Prod.ext
  · simp only [Prod.fst_sum,Prod.smul_fst,vertex,smul_eq_mul,mul_one,F.height]
  simp only [Prod.snd_sum,Prod.smul_snd]
  exact congrArg Prod.snd h

theorem barycentric (F : Frame β ι) [DecidableEq β] (i j : β) :
    F.coord (vertex (F.vertices i)) j = if j = i then 1 else 0 := by
  have h : vertex (F.vertices i) = F.coord.symm (ray i) :=
    (lift_ray (embedZ ∘ F.vertices) i).symm.trans (F.inverse _).symm
  rw [h,F.coord.apply_symm_apply]
  simp [ray,Pi.single_apply]

def shares (F : Frame β ι) (G : Frame γ ι) (p : Space ι) : Prop :=
  ∀ i, 0 < F.coord p i → ∃ j, F.vertices i = G.vertices j

theorem transfer {p : Space ι} (hp : 0 ≤ F.coord p) (hs : shares F G p)
    {j : γ} (hj : 0 < G.coord p j) :
    ∃ i, F.vertices i = G.vertices j ∧ F.coord p i = G.coord p j := by
  classical
  have h : (∑ i, F.coord p i * G.coord (vertex (F.vertices i)) j) = G.coord p j := by
    simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      using congrArg (fun x => G.coord x j) (reconstruction F p)
  have aux (i) (hi : F.vertices i ≠ G.vertices j) :
      F.coord p i * G.coord (vertex (F.vertices i)) j = 0 := by
    rcases (show 0 ≤ F.coord p i from hp i).eq_or_lt with hz|hz
    · rw [←hz,zero_mul]
    obtain ⟨k,hk⟩ := hs _ hz
    have hn : j ≠ k := fun he => hi (he.symm ▸ hk)
    rw [hk,barycentric,ite_eq_right hn,mul_zero]
  obtain ⟨i,hi⟩ : ∃ i, F.vertices i = G.vertices j := by
    by_contra! hn
    rw [sum_eq_zero (fun i _ => aux i (hn i))] at h
    exact hj.ne h
  refine ⟨i,hi,?_⟩
  rw [sum_eq_single_of_mem i (mem_univ _) (fun l _ hl => aux l (by
    intro e
    have he := barycentric F l i
    rw [e,←hi,barycentric,ite_eq_left rfl,ite_eq_right hl.symm] at he
    exact one_ne_zero he)),hi,barycentric,ite_eq_left rfl,mul_one] at h
  exact h

theorem carry {p : Space ι} (hp : 0 ≤ F.coord p) (hs : shares F G p) : 0 ≤ G.coord p := by
  classical
  intro j
  have h := congrArg (fun x => G.coord x j) (reconstruction F p)
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  rw [Pi.zero_apply,←h]
  apply sum_nonneg
  intro i _
  rcases (show 0 ≤ F.coord p i from hp i).eq_or_lt with hz|hz
  · rw [←hz,zero_mul]
  obtain ⟨k,hk⟩ := hs _ hz
  rw [hk,barycentric]
  exact mul_nonneg hz.le (by split <;> norm_num)

variable [DecidableEq β] (F) (v : ι → ℤ)

def exchange (i : β) : Space ι →ₗ[ℝ] (β → ℝ) where
  toFun x j := if j = i then F.coord x j / F.coord (vertex v) j
    else F.coord x j - F.coord x i / F.coord (vertex v) i * F.coord (vertex v) j
  map_add' p q := by
    ext j
    simp only [map_add,Pi.add_apply]
    split <;> ring
  map_smul' t p := by
    ext j
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split <;> ring

theorem exchange_left (i : β) (hi : 0 < F.coord (vertex v) i) (p : Space ι) :
    liftMap (embedZ ∘ Function.update F.vertices i v) (exchange F v i p) = p := by
  let t := F.coord p i / F.coord (vertex v) i
  let a := F.coord (p - t • vertex v)
  have ha : a i = 0 := by simp [a,t,div_mul_cancel₀ _ hi.ne']
  have e : exchange F v i p = a + t • ray i := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [exchange,t,ha,ray]
    simp [exchange,a,ray,hj,t]
  have he : liftMap (embedZ ∘ Function.update F.vertices i v) a =
      liftMap (embedZ ∘ F.vertices) a := by
    refine Prod.ext rfl ?_
    change (∑ j, a j • embedZ (Function.update F.vertices i v j)) =
      ∑ j, a j • embedZ (F.vertices j)
    exact sum_congr rfl fun j _ => by
      by_cases h : j = i
      · simp [h,ha]
      rw [Function.update_of_ne h]
  rw [e,map_add,map_smul,lift_ray,Function.comp_apply,Function.update_self,he,←F.inverse]
  exact (congrArg (· + t • vertex v) (F.coord.symm_apply_apply _)).trans (sub_add_cancel _ _)

def exchanged [Fintype ι] (i : β) (hi : 0 < F.coord (vertex v) i) : Frame β ι := by
  have hi' := Function.LeftInverse.injective (exchange_left F v i hi)
  have h := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    F.coord.finrank_eq).mp hi'
  refine ⟨Function.update F.vertices i v,LinearEquiv.ofBijective _ ⟨hi',h⟩,?_⟩
  intro x
  obtain ⟨p,rfl⟩ := h x
  exact ((LinearEquiv.ofBijective _ ⟨hi',h⟩).symm_apply_apply p).trans
    (exchange_left F v i hi p).symm

def Piece :=
  {a : Option β // (∀ i, a = some i → (0 ≤ F.coord (vertex v) ∧ 0 < F.coord (vertex v) i)) ∧
    (a = none → ¬ 0 ≤ F.coord (vertex v))}

namespace Piece

variable {F v} [Fintype ι]
instance : Fintype (Piece F v) := by classical unfold Piece; infer_instance

def cut (h : 0 ≤ F.coord (vertex v)) (i : posRays (F.coord (vertex v))) : Piece F v :=
  ⟨some i.val,fun j he => ⟨h,Option.some.inj he ▸ (mem_filter.mp i.property).2⟩,by simp⟩

def stay (h : ¬ 0 ≤ F.coord (vertex v)) : Piece F v :=
  ⟨none,by simp,fun _ => h⟩

omit [DecidableEq β] [Fintype ι] in
theorem cases {P : Piece F v → Prop}
    (h₀ : ∀ h, P (stay h)) (h₁ : ∀ h i, P (cut h i)) (a : Piece F v) : P a := by
  obtain ⟨_|i,ha,hb⟩ := a
  · exact h₀ (hb rfl)
  exact h₁ (ha i rfl).1 ⟨i,mem_filter.mpr ⟨mem_univ _,(ha i rfl).2⟩⟩

variable (a : Piece F v)

def frame : Frame β ι :=
  if h : a.val = none then F else
    exchanged F v (a.val.get (Option.isSome_iff_ne_none.mpr h))
      (a.property.1 _ (Option.some_get _).symm).2

theorem frame_stay (h : ¬ 0 ≤ F.coord (vertex v)) : (stay h).frame = F := by
  simp [frame,stay]

theorem frame_cut (h : 0 ≤ F.coord (vertex v)) (i : posRays (F.coord (vertex v))) :
    (cut h i).frame = exchanged F v i.val (mem_filter.mp i.property).2 := by
  simp [frame,cut]

def scale (p : Space ι) : ℝ := a.val.elim 0 fun i => a.frame.coord p i

theorem scale_cut (h : 0 ≤ F.coord (vertex v)) (i : posRays (F.coord (vertex v)))
    (p : Space ι) : (cut h i).scale p = F.coord p i / F.coord (vertex v) i := by
  change (cut h i).frame.coord p i = _
  rw [frame_cut]
  change exchange F v i p i = _
  simp [exchange]

variable {p : Space ι}

theorem nonneg (hp : 0 ≤ a.frame.coord p) : 0 ≤ a.scale p := by
  unfold scale
  cases a.val with
  | none => exact le_rfl
  | some i => exact hp i

theorem old (j : β) (hj : a.val ≠ some j) :
    a.frame.vertices j = F.vertices j ∧
    a.frame.coord p j = F.coord (p - a.scale p • vertex v) j := by
  revert hj
  induction a using cases with
  | h₀ h =>
    intro _
    rw [frame_stay,show (stay h).scale p = 0 from rfl,zero_smul,sub_zero]
    exact ⟨rfl,rfl⟩
  | h₁ h i =>
   intro hn
   have hn' : j ≠ i.val := fun e => hn (congrArg some e.symm)
   rw [frame_cut,scale_cut]
   refine ⟨Function.update_of_ne hn' _ _,?_⟩
   change exchange F v i p j = _
   simp [exchange,hn']

theorem new (j : β) (hj : a.val = some j) :
    a.frame.vertices j = v ∧ a.frame.coord p j = a.scale p ∧
    F.coord (p - a.scale p • vertex v) j = 0 := by
  revert hj
  induction a using cases
  · intro hn; change none = some j at hn; contradiction
  rename_i h i
  intro hn
  obtain rfl : i.val = j := Option.some.inj hn
  refine ⟨?_,rfl,?_⟩
  · rw [frame_cut]
    exact Function.update_self _ _ _
  rw [scale_cut,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    div_mul_cancel₀ _ (mem_filter.mp i.property).2.ne',sub_self]

theorem residual (hp : 0 ≤ a.frame.coord p) :
    0 ≤ F.coord (p - a.scale p • vertex v) := by
  intro j
  by_cases hj : a.val = some j
  · rw [(a.new (p := p) j hj).2.2]
    exact le_rfl
  rw [←(a.old j hj).2]
  exact hp j

theorem affected (hp : 0 < a.scale p) : 0 ≤ F.coord (vertex v) := by
  by_contra h
  have e : a.val = none := Option.eq_none_iff_forall_not_mem.mpr fun i hi =>
    h (a.property.1 _ hi).1
  simp [scale,e] at hp

theorem parent (hp : 0 ≤ a.frame.coord p) : 0 ≤ F.coord p := by
  rcases (a.nonneg hp).eq_or_lt with ht | ht
  · simpa only [←ht,zero_smul,sub_zero] using a.residual hp
  have h := add_nonneg (a.residual hp) (smul_nonneg ht.le (a.affected ht))
  rwa [map_sub,map_smul,sub_add_cancel] at h

theorem strict (hp : ∀ j, 0 < a.frame.coord p j) : ∀ j, 0 < F.coord p j := by
  intro j
  have ht := a.nonneg (p := p) fun j => (hp j).le
  rcases ht.eq_or_lt with ht'|ht'
  · have he (i : β) (hi : a.val = some i) := ((hp i).trans_eq (a.new _ hi).2.1).ne ht'
    simpa only [←ht',zero_smul,sub_zero] using (hp j).trans_eq (a.old j (he j)).2
  by_cases hj : a.val = some j
  · have e := (a.new (p := p) j hj).2.2
    rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero] at e
    exact e.symm ▸ mul_pos ht' (a.property.1 _ hj).2
  have h := (hp j).trans_eq (a.old j hj).2
  rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_pos] at h
  exact lt_of_le_of_lt (mul_nonneg ht (a.affected ht' _)) h

end Piece

end AlgebraicLifting.HStarV7
