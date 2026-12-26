import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace NumberFieldTwoTorsionV3.MultiPrime

open Module LinearMap Submodule
variable {K X : Type} [Field K] [AddCommGroup X] [Module K X]

/-- Restrict to one polar hyperplane. Its radical is exactly its perpendicular. -/
theorem polar_kernel (B : LinearMap.BilinForm K X) (alt : B.IsAlt) (x : X) :
    let W := ker (B x)
    (ker (B.restrict W)).map W.subtype = B.orthogonal W := by
  intro W
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    intro t ht
    apply alt.eq_iff.mpr
    exact LinearMap.congr_fun (mem_ker.mp hz) (⟨t,ht⟩ : W)
  · intro hy
    have h : y ∈ W := hy x (alt x)
    refine ⟨⟨y,h⟩, mem_ker.mpr ?_, rfl⟩
    apply LinearMap.ext
    intro t
    exact alt.eq_iff.mpr (hy t t.property)

/-- The radical gains one dimension and the ambient dimension drops by one. -/
theorem alt_even (n : ℕ) : ∀ (Y : Type) [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K Y], finrank K Y = n → ∀ B : LinearMap.BilinForm K Y,
    B.IsAlt → finrank K (range B) % 2 = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Y _ _ _ hn B alt
    by_cases h : ∀ x, B x = 0
    · have hB : B = 0 := LinearMap.ext h
      rw [hB, LinearMap.range_zero, finrank_bot]
    push Not at h
    obtain ⟨x,hx⟩ := h
    let W := ker (B x)
    have hw : finrank K W + 1 = finrank K Y := Dual.finrank_ker_add_one_of_ne_zero hx
    have hle : ker B ≤ W := by
      intro y hy
      exact alt.eq_iff.mpr (LinearMap.congr_fun (mem_ker.mp hy) x)
    have hh := BilinForm.finrank_add_finrank_orthogonal' (B := B) W
    rw [inf_eq_right.mpr hle] at hh
    have he : finrank K (ker (B.restrict W)) = finrank K (B.orthogonal W) := by
      rw [← finrank_map_subtype_eq W, polar_kernel B alt x]
    have ht := ih (finrank K W) (by omega) W rfl (B.restrict W) (fun t => alt t)
    have hu := B.finrank_range_add_finrank_ker
    have hv := (B.restrict W).finrank_range_add_finrank_ker
    omega

/-- The domain is the intersection of the global and horizontal spaces. -/
def domain (H : LinearMap.BilinForm K X) (G U : Submodule K X) :=
  G ⊓ H.orthogonal U

def obstruction (H : LinearMap.BilinForm K X) (G U : Submodule K X)
    (lift : domain H G U →ₗ[K] X) : LinearMap.BilinForm K (domain H G U) :=
  H.comp lift (domain H G U).subtype

variable (H : LinearMap.BilinForm K X) (G U : Submodule K X)

/-- Equality of obstruction forms for two choices of the second coordinate. -/
theorem independent (f g : domain H G U →ₗ[K] X) (diff : ∀ x, f x - g x ∈ U) :
    obstruction H G U f = obstruction H G U g := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  have h : H (f x - g x) y = 0 := y.property.2 _ (diff x)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h
  exact h

theorem alternating (self : H.orthogonal G = G) (f : domain H G U →ₗ[K] X)
    (a : X) (ha : a ∈ G) (steinberg : ∀ x, H (f x) x = H a x) :
    (obstruction H G U f).IsAlt := by
  intro x
  have hx : x.val ∈ H.orthogonal G := self.symm ▸ x.property.1
  exact (steinberg x).trans (hx a ha)

/-- A lift has a global representative precisely on the radical. -/
theorem radical (symm : H.IsSymm) (perp : H.orthogonal (domain H G U) = G ⊔ U)
    (f : domain H G U →ₗ[K] X) (x : domain H G U) :
    x ∈ ker (obstruction H G U f) ↔ ∃ y ∈ G, f x - y ∈ U := by
  have eq : x ∈ ker (obstruction H G U f) ↔ f x ∈ H.orthogonal (domain H G U) := by
    constructor
    · intro h y hy
      rw [symm.eq]
      exact LinearMap.congr_fun (mem_ker.mp h) (⟨y,hy⟩ : domain H G U)
    · intro h
      apply mem_ker.mpr
      apply LinearMap.ext
      intro y
      exact (symm.eq _ _).trans (h _ y.property)
  rw [eq, perp, Submodule.mem_sup]
  constructor
  · rintro ⟨y,hy,z,hz,h⟩
    exact ⟨y,hy,by rw [← h, add_sub_cancel_left]; exact hz⟩
  · rintro ⟨y,hy,h⟩
    exact ⟨y,hy,_,h,add_sub_cancel _ _⟩

variable [FiniteDimensional K X]

theorem defect_identity (nd : H.Nondegenerate) (self : H.orthogonal G = G) :
    finrank K (G ⊓ U : Submodule K X) + finrank K G =
      finrank K U + finrank K (domain H G U) := by
  have eq : H.orthogonal (G ⊔ U) = domain H G U := by
    unfold domain
    conv_rhs => lhs; rw [← self]
    ext x
    constructor
    · intro h
      exact ⟨fun y hy => h y ((show G ≤ G ⊔ U from le_sup_left) hy),fun y hy => h y ((show U ≤ G ⊔ U from le_sup_right) hy)⟩
    · rintro ⟨h,g⟩ y hy
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
      rw [map_add, LinearMap.add_apply, h _ ha, g _ hb, zero_add]
  have e := BilinForm.finrank_add_finrank_orthogonal' (B := H) (G ⊔ U)
  have t := BilinForm.finrank_add_finrank_orthogonal' (B := H) G
  rw [eq, nd.ker_eq_bot, inf_bot_eq, finrank_bot] at e
  rw [self, nd.ker_eq_bot, inf_bot_eq, finrank_bot] at t
  have := G.finrank_sup_add_finrank_inf_eq U
  omega

/-- Additive form of the exact formula, including the signed defect. -/
theorem parity (nd : H.Nondegenerate) (self : H.orthogonal G = G)
    (f : domain H G U →ₗ[K] X) (a : X) (ha : a ∈ G)
    (steinberg : ∀ x, H (f x) x = H a x)
    {S : Type} [AddCommGroup S] [Module K S] [FiniteDimensional K S]
    (first : S →ₗ[K] domain H G U)
    (image : range first = ker (obstruction H G U f))
    (vertical : ker first ≃ₗ[K] ↥(G ⊓ U : Submodule K X)) :
    finrank K S + finrank K (range (obstruction H G U f)) =
      finrank K (G ⊓ U : Submodule K X) + finrank K (domain H G U) ∧
    (finrank K S + finrank K G) % 2 = finrank K U % 2 ∧
    finrank K U ≤ finrank K S + finrank K G := by
  have ev := alt_even (K := K) _ _ rfl _ (alternating H G U self f a ha steinberg)
  have he := defect_identity H G U nd self
  have hd := first.finrank_range_add_finrank_ker
  rw [image, vertical.finrank_eq] at hd
  have := (obstruction H G U f).finrank_range_add_finrank_ker
  omega

variable {State : Type}
inductive Walk (move : State → State → Prop) : State → State → ℕ → Prop
  | start (s : State) : Walk move s s 0
  | step {s t u : State} {k : ℕ} : move s t → Walk move t u k → Walk move s u (k+1)

/-- The intermediate state of an escape retains its size but changes its directions. -/
theorem two_step (move : State → State → Prop) (size : State → ℕ) (j : ℕ)
    (lower : ∀ s t, move s t → j ≤ size s → j ≤ size t)
    (drop : ∀ s, j + 2 ≤ size s → (size s-j) % 2 = 0 →
      ∃ t, size t + 2 = size s ∧ (move s t ∨ ∃ z, move s z ∧ move z t))
    (s : State) (hj : j ≤ size s) (hp : (size s-j) % 2 = 0) :
    (∀ t k, Walk move s t k → j ≤ size t) ∧
    ∃ t k, k ≤ size s-j ∧ size t = j ∧ Walk move s t k := by
  constructor
  · intro t k w
    clear hp
    induction w with
    | start => assumption
    | step h _ ih => exact ih (lower _ _ h hj)
  · suffices ∀ n, ∀ r, size r = n → j ≤ n → (n-j) % 2 = 0 →
        ∃ t k, k ≤ n-j ∧ size t = j ∧ Walk move r t k from this _ s rfl hj hp
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro r hr hl he
      by_cases eq : n = j
      · exact ⟨r,0,by omega,by omega,.start r⟩
      obtain ⟨t,ht,w⟩ := drop r (by omega) (by omega)
      obtain ⟨u,k,hk,hu,v⟩ := ih (size t) (by omega) t rfl (by omega) (by omega)
      rcases w with h | ⟨z,h,g⟩
      · exact ⟨u,k+1, by omega, hu, .step h v⟩
      · exact ⟨u,k+2, by omega, hu, .step h (.step g v)⟩

end NumberFieldTwoTorsionV3.MultiPrime
