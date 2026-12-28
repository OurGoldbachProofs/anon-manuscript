import CernySynchronizingAndSpectralDescentSystems.CsaAscent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

variable {Q P L : Type} [Fintype Q] {A : DFA Q L} {π : Q → P}

def reading (A : DFA Q L) (π : Q → P) (w : List L) :
    (P → ℚ) →ₗ[ℚ] ((Q → ℚ) × ℚ) where
  toFun f := (fun x => f (π (act A w x)), ∑ x, f (π x))
  map_add' := fun _ _ => Prod.ext rfl (Finset.sum_add_distrib)
  map_smul' := fun _ _ => Prod.ext rfl (Finset.mul_sum _ _ _).symm

def layers (A : DFA Q L) (π : Q → P) (k : ℕ) :=
  Submodule.span ℚ {v | ∃ (w : List L) (f : P → ℚ), w.length ≤ k ∧ v = reading A π w f}

theorem layer_grow (A : DFA Q L) (π : Q → P) (k : ℕ) :
    layers A π k ≤ layers A π (k+1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,f,hw,rfl⟩
  exact Submodule.subset_span ⟨w,f,hw.trans (Nat.le_succ k),rfl⟩

theorem layer_step {k : ℕ} {v : (Q → ℚ) × ℚ} (h : v ∈ layers A π k) (a : L) :
    (v.1 ∘ A.step a,v.2) ∈ layers A π (k+1) := by
  unfold layers at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,f,hw,rfl⟩ := hx
    exact Submodule.subset_span ⟨a::w,f,Nat.succ_le_succ hw,rfl⟩
  | zero => exact (layers A π (k+1)).zero_mem
  | add x y _ _ ih jh => exact (layers A π (k+1)).add_mem ih jh
  | smul c x _ ih => exact (layers A π (k+1)).smul_mem c ih

theorem layer_closed {k : ℕ} (he : layers A π k = layers A π (k+1))
    (u : List L) (f : P → ℚ) : reading A π u f ∈ layers A π k := by
  induction u with
  | nil => exact Submodule.subset_span ⟨[],f,Nat.zero_le _,rfl⟩
  | cons a u ih =>
    rw [he]
    exact layer_step ih a

theorem layer_vanish {k : ℕ}
    (h : ∀ w : List L, w.length ≤ k → ∀ f : P → ℚ,
      ∑ x, f (π (act A w x)) = ∑ x, f (π x))
    {v : (Q → ℚ) × ℚ} (hv : v ∈ layers A π k) : ∑ x, v.1 x = v.2 := by
  unfold layers at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,f,hw,rfl⟩ := hx
    exact h w hw f
  | zero => simp
  | add x y _ _ ih jh => simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Finset.sum_add_distrib, ih, jh]
  | smul c x _ ih => simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      smul_eq_mul, ← Finset.mul_sum, ih]

variable [Fintype P]

theorem projection_escape (hπ : Function.Surjective π)
    (u : List L) (f : P → ℚ) (hu : ∑ x, f (π (act A u x)) ≠ ∑ x, f (π x)) :
    ∃ w : List L, w.length ≤ Fintype.card Q - Fintype.card P + 1 ∧
      ∃ g : P → ℚ, ∑ x, g (π (act A w x)) ≠ ∑ x, g (π x) := by
  let B := Fintype.card Q - Fintype.card P + 1
  by_contra! hz
  have hout (k : ℕ) (hk : k ≤ B) : reading A π u f ∉ layers A π k := by
    intro hh
    exact hu (layer_vanish (fun w hw => hz w (hw.trans hk)) hh)
  have hd (k : ℕ) (hk : k ≤ B) :
      Fintype.card P + k ≤ Module.finrank ℚ (layers A π k) := by
    induction k with
    | zero =>
      have hi : Function.Injective (reading A π []) := by
        intro g h he
        funext y
        obtain ⟨x,rfl⟩ := hπ y
        exact congrFun (congrArg Prod.fst he) x
      have sub : LinearMap.range (reading A π []) ≤ layers A π 0 := by
        rintro _ ⟨g,rfl⟩
        exact Submodule.subset_span ⟨[],g,le_refl _,rfl⟩
      have hm := Submodule.finrank_mono sub
      rw [LinearMap.finrank_range_of_inj hi,Module.finrank_pi] at hm
      exact hm
    | succ k ih =>
      have hle : k ≤ B := by omega
      have hne : layers A π k ≠ layers A π (k+1) :=
        fun he => hout k hle (layer_closed he u f)
      exact lt_of_le_of_lt (ih hle) (Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne (layer_grow A π k) hne))
  have hne : layers A π B ≠ ⊤ := by
    intro he
    apply hout B le_rfl
    rw [he]
    exact Submodule.mem_top
  have hi := Submodule.finrank_lt hne
  rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_self] at hi
  have hm := hd B le_rfl
  unfold B at hm hi
  omega

def balance (π : Q → P) [DecidableEq P] (A : DFA Q L) (w : List L) (t : P) : ℤ :=
  (∑ x, if π (act A w x) = t then (1 : ℤ) else 0) -
    ∑ x, if π x = t then (1 : ℤ) else 0

theorem short_imbalance [DecidableEq P] [Nontrivial P] (hπ : Function.Surjective π)
    (h : IsSynchronizing A) :
    ∃ w : List L, w.length ≤ Fintype.card Q - Fintype.card P + 1 ∧
      ∃ t, balance π A w t ≠ 0 := by
  obtain ⟨u,q,hu⟩ := h
  obtain ⟨y,hy⟩ := exists_ne (π q)
  obtain ⟨x,hx⟩ := hπ y
  let f : P → ℚ := fun t => if t = y then 1 else 0
  have he : ∑ x, f (π (act A u x)) ≠ ∑ x, f (π x) := by
    have hpos : 0 < ∑ x, f (π x) := Finset.sum_pos'
      (by intro i _; unfold f; split <;> norm_num) ⟨x,Finset.mem_univ _,by simp [f,hx]⟩
    simpa [f,hu,hy.symm] using hpos.ne
  obtain ⟨w,hw,g,hg⟩ := projection_escape hπ u f he
  refine ⟨w,hw,?_⟩
  by_contra! hall
  apply hg
  rw [← Finset.sum_fiberwise Finset.univ (fun x => π (act A w x)) (fun x => g (π (act A w x))),
      ← Finset.sum_fiberwise Finset.univ π (fun x => g (π x))]
  apply Finset.sum_congr rfl
  intro t _
  have hh := hall t
  simp only [balance, Finset.sum_boole, sub_eq_zero, Int.natCast_inj] at hh
  have fibre (r : Q → P) :
      (∑ x with r x = t, g (r x)) = (Finset.univ.filter (fun x => r x = t)).card • g t := by
    rw [← Finset.sum_const]
    exact Finset.sum_congr rfl fun x hx' => congrArg g (Finset.mem_filter.mp hx').2
  exact (fibre (fun x => π (act A w x))).trans (by rw [hh, fibre π])

end CernySynchronizingAndSpectralDescentSystems
