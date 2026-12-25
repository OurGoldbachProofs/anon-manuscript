import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Module.Basic

/-! Uniqueness of localization at the powers of one integer. -/
noncomputable section
namespace CondensedDeepExt

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {p : ℕ} {f : A →+ B} {g : A →+ C}

lemma power_bijective (h : Function.Bijective (fun b : B => p • b)) (n : ℕ) :
    Function.Bijective (fun b : B => p^n • b) := by
  induction n with
  | zero => simp only [pow_zero, one_smul]; exact Function.bijective_id
  | succ n ih =>
    simp only [pow_succ', mul_smul]
    exact h.comp ih

def scaledRelation (p : ℕ) (f : A →+ B) (g : A →+ C) (b : B) (c : C) : Prop :=
  ∃ (n : ℕ) (x : A), f x = p^n • b ∧ g x = p^n • c

lemma scaled_symm {b : B} {c : C} (h : scaledRelation p f g b c) :
    scaledRelation p g f c b := by
  obtain ⟨n,x,hx,hy⟩ := h
  exact ⟨n,x,hy,hx⟩

lemma scaled_some (g : A →+ C) (hb : ∀ b : B, ∃ n : ℕ, p^n • b ∈ f.range)
    (uc : Function.Bijective (fun c : C => p • c)) (b : B) :
    ∃ c, scaledRelation p f g b c := by
  obtain ⟨n,x,hx⟩ := hb b
  obtain ⟨c,hc⟩ := (power_bijective uc n).surjective (g x)
  exact ⟨c,n,x,hx,hc.symm⟩

lemma scaled_add {b b' : B} {c c' : C} (h : scaledRelation p f g b c)
    (h' : scaledRelation p f g b' c') : scaledRelation p f g (b+b') (c+c') := by
  obtain ⟨n,x,hx,hy⟩ := h
  obtain ⟨m,x',hx',hy'⟩ := h'
  refine ⟨n+m,p^m • x + p^n • x', ?_, ?_⟩
  · rw [map_add,map_nsmul,map_nsmul,hx,hx',← mul_smul,← mul_smul,
      mul_comm (p^m),pow_add,smul_add]
  · rw [map_add,map_nsmul,map_nsmul,hy,hy',← mul_smul,← mul_smul,
      mul_comm (p^m),pow_add,smul_add]

lemma scaled_unique (hf : Function.Injective f)
    (uc : Function.Bijective (fun c : C => p • c)) {b : B} {c c' : C}
    (h : scaledRelation p f g b c) (h' : scaledRelation p f g b c') : c = c' := by
  obtain ⟨n,x,hx,hy⟩ := h
  obtain ⟨m,x',hx',hy'⟩ := h'
  have he : p^m • x = p^n • x' := hf (by
    rw [map_nsmul,map_nsmul,hx,hx',← mul_smul,← mul_smul,mul_comm (p^m)])
  apply (power_bijective uc (n+m)).injective
  have e := congrArg g he
  rw [map_nsmul,map_nsmul,hy,hy',← mul_smul,← mul_smul,mul_comm (p^m)] at e
  simpa only [pow_add] using e

def invertPrime (p : ℕ) (f : A →+ B) (g : A →+ C)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hb : ∀ b : B, ∃ n : ℕ, p^n • b ∈ f.range)
    (hc : ∀ c : C, ∃ n : ℕ, p^n • c ∈ g.range)
    (ub : Function.Bijective (fun b : B => p • b))
    (uc : Function.Bijective (fun c : C => p • c)) : B ≃+ C where
  toFun b := (scaled_some g hb uc b).choose
  invFun c := (scaled_some f hc ub c).choose
  left_inv b := scaled_unique hg ub (scaled_some f hc ub _).choose_spec
    (scaled_symm (scaled_some g hb uc b).choose_spec)
  right_inv c := scaled_unique hf uc (scaled_some g hb uc _).choose_spec
    (scaled_symm (scaled_some f hc ub c).choose_spec)
  map_add' x y := scaled_unique hf uc (scaled_some g hb uc _).choose_spec
    (scaled_add (scaled_some g hb uc x).choose_spec (scaled_some g hb uc y).choose_spec)

lemma invertPrime_apply (hf : Function.Injective f) (hg : Function.Injective g)
    (hb : ∀ b : B, ∃ n : ℕ, p^n • b ∈ f.range)
    (hc : ∀ c : C, ∃ n : ℕ, p^n • c ∈ g.range)
    (ub : Function.Bijective (fun b : B => p • b))
    (uc : Function.Bijective (fun c : C => p • c)) (x : A) :
    invertPrime p f g hf hg hb hc ub uc (f x) = g x :=
  scaled_unique hf uc (scaled_some g hb uc _).choose_spec
    ⟨0,x,by rw [pow_zero,one_smul],by rw [pow_zero,one_smul]⟩

end CondensedDeepExt
