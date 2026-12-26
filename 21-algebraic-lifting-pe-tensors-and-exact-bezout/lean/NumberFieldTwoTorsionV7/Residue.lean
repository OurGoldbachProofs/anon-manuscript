import NumberFieldTwoTorsionV7.Binary
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsionV7.Residue
open Separation Paired Depth

variable {K E F I k R : Type} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [Field k] [CommRing R]

/-- The coefficients are units before multiplication by π^j.
The sign of a leading difference is immaterial in residue characteristic two. -/
structure Data (P : Boundary K E F I) (e b p : Nat) (k R : Type)
    [Field k] [CommRing R] where
  U : Nat → Set E
  top : ∀ x ∈ U (2*e+1), P.output x = 0
  start : P.a ∈ U (2*e-b)
  test : E → Test K
  detects : ∀ d, 2*e ≤ d+b → d ≤ 2*e → ∀ δ ∈ U d, P.output δ ≠ 0 → nonzero (test δ)
  lead : Nat → E → k
  step : ∀ d, 2*e ≤ d+b → d ≤ 2*e → ∀ δ ∈ U d, lead d δ = 0 → δ ∈ U (d+1)
  π : R
  red : R →+* k
  onto : Function.Surjective red
  uniform : red π = 0
  χ : k → Bool
  cancel : ∀ x y, χ x = χ y → χ (x-y) = false
  flip : ∃ x, χ x = true
  bit : Nat → R → Bool
  col : Nat → R → E
  shift : ∀ j v, 0 < j → red v ≠ 0 → ∀ n t, b ≤ n →
    bit j (v*(1+π^n*t)) =
      if n = b ∧ χ (red t) = true then !(bit j v) else bit j v
  pair : ∀ d j, 2*e ≤ d+b → Level e d p j → ∀ δ ∈ U d, ∀ v, red v ≠ 0 →
    witness P (test δ) (bit j v) (col j v)
  single : ∀ d, 0 < d → ∀ δ ∈ U d, ∀ v, red v = lead d δ → red v ≠ 0 →
    δ - col d v ∈ U (d+1)
  quotient : ∀ d j, 0 < j → j < d → ∀ δ ∈ U d, ∀ v w l, red v ≠ 0 →
    (1-π^j*w) - (1-π^j*v) = -(π^d*l) → red l = lead d δ →
    δ - (col j w - col j v) ∈ U (d+1)

variable {P : Boundary K E F I} {e b p : Nat}

theorem same_residue (G : Data P e b p k R) (n : Nat) (pos : 0 < n) (v w : R) :
    G.red (v*(1+G.π^n*w)) = G.red v := by
  rw [map_mul,map_add,map_one,map_mul,map_pow,G.uniform,zero_pow (by omega : n ≠ 0)]
  simp

theorem correct (G : Data P e b p k R) (_pos : 0 < b) (j : Nat) (hj : 0 < j)
    (v : R) (nv : G.red v ≠ 0) (c : Bool) :
    ∃ t, G.bit j (v*(1+G.π^b*t)) = c := by
  by_cases he : G.bit j v = c
  · exact ⟨0,by simpa using he⟩
  obtain ⟨x,hx⟩ := G.flip
  obtain ⟨t,ht⟩ := G.onto x
  refine ⟨t,?_⟩
  rw [G.shift j v hj nv b t (by omega),ht,hx,ite_eq_left ⟨rfl,rfl⟩]
  cases c <;> cases h : G.bit j v <;> simp_all

theorem chosen (G : Data P e b p k R) (pos : 0 < b) (j : Nat) (hj : 0 < j)
    (r : k) (nr : r ≠ 0) (c : Bool) : ∃ v, G.red v = r ∧ G.bit j v = c := by
  obtain ⟨w,hw⟩ := G.onto r
  obtain ⟨t,ht⟩ := correct G pos j hj w (by rw [hw]; exact nr) c
  exact ⟨_,(same_residue G b pos w t).trans hw,ht⟩

theorem move (G : Data P e b p k R) (pos : 0 < b) (j n : Nat) (hj : 0 < j)
    (hn : 0 < n) (v u : R) (nv : G.red v ≠ 0) (safe : n = b → G.χ (G.red u) = false) :
    ∃ w l, G.red w = G.red v ∧ G.bit j w = G.bit j v ∧
      w-v = G.π^n*l ∧ G.red l = G.red v * G.red u := by
  let z := v*(1+G.π^n*u)
  have hz : G.red z = G.red v := same_residue G _ hn v u
  by_cases ge : b ≤ n
  · refine ⟨z,v*u,hz,?_,by unfold z; ring,map_mul _ _ _⟩
    unfold z
    rw [G.shift j v hj nv n u ge,ite_eq_right]
    rintro ⟨h,q⟩
    rw [safe h] at q
    contradiction
  obtain ⟨t,ht⟩ := correct G pos j hj z (hz ▸ nv) (G.bit j v)
  refine ⟨_,v*u + G.π^(b-n)*z*t,(same_residue G _ pos _ _).trans hz,ht,?_,?_⟩
  · have hh : G.π^b = G.π^n * G.π^(b-n) := by rw [← pow_add,Nat.add_sub_of_le (by omega : n ≤ b)]
    rw [hh]
    unfold z
    ring
  rw [map_add,map_mul,map_mul,map_mul,map_pow,G.uniform,zero_pow (by omega : b-n ≠ 0)]
  simp

theorem points (G : Data P e b p k R) (pos : 0 < b)
    (d j : Nat) (sh : 2*e ≤ d+b) (lvl : Level e d p j) (δ : E) (mem : δ ∈ G.U d)
    (nz : G.lead d δ ≠ 0) (r u : k) (nr : r ≠ 0) (eq : r*u = G.lead d δ)
    (safe : d = j+b → G.χ u = false) (c : Bool) :
    Leading P (G.test δ) c δ (G.U (d+1)) := by
  have hj := lvl.1
  rcases lvl.2.1.eq_or_lt with same|lt
  · subst j
    obtain ⟨v,hv,bv⟩ := chosen G pos d hj _ nz c
    have hnv : G.red v ≠ 0 := by rw [hv]; exact nz
    refine ⟨_,0,bv ▸ G.pair d d sh lvl δ mem v hnv,.inl rfl,?_⟩
    rw [sub_zero]
    exact G.single d hj δ mem v hv hnv
  obtain ⟨v,hv,bv⟩ := chosen G pos j hj r nr c
  have hnv : G.red v ≠ 0 := by rw [hv]; exact nr
  obtain ⟨y,hy⟩ := G.onto u
  obtain ⟨w,l,hw,bw,dl,hl⟩ := move G pos j (d-j) hj (by omega) v y hnv
    (fun he => by rw [hy]; exact safe (by omega))
  have hnw : G.red w ≠ 0 := hw ▸ hnv
  refine ⟨G.col j w,G.col j v,?_,.inr ?_,?_⟩
  · rw [← bv,← bw]
    exact G.pair d j sh lvl δ mem w hnw
  · rw [← bv]
    exact G.pair d j sh lvl δ mem v hnv
  apply G.quotient d j hj lt δ mem v w l hnv
  · calc
      _ = -(G.π^j*(w-v)) := by ring
      _ = _ := by rw [dl,← mul_assoc,← pow_add,Nat.add_sub_of_le lt.le]
  rw [hl,hv,hy,eq]

def layers (G : Data P e b p k R) (pos : 0 < b) : Layers P e b p k :=
  ⟨G.U,G.top,G.start,G.test,G.detects,G.lead,G.step,G.χ,G.cancel,points G pos⟩


/-- The three local alternatives in the two-element residue case.
The first uses both character values at infinity, the second two
near-root points and the third the common torsion translates. -/
def Small (G : Data P e b p k R) : Prop :=
  (∀ c, Leading P (G.test P.a) c P.a (G.U 4)) ∨
  Binary.RootRows P (G.test P.a) (G.U 4) ∨
  ∃ x y, x ∈ common P ∧ y ∈ common P ∧ P.a - (x-y) ∈ G.U 4

theorem uniform (two : (1 : K)+1 = 0) (h : Shallow P)
    (G : Data P e b p k R) (μ : Nat) (eb : b < e) (pos : 0 < b) (par : p < 2)
    (edge : e = 2 → b = 1 → p = 0 → (∃ v : k, v ≠ 0 ∧ v ≠ 1) ∨ Small G)
    (lower : ∀ i, μ ≤ P.nullity i) : μ = 0 := by
  by_cases z : μ = 0
  · exact z
  have bad : ∀ i, P.nullity i ≠ 0 := fun i h0 => z (Nat.eq_zero_of_le_zero (h0 ▸ lower i))
  refine minimum two P h e b p μ (layers G pos) eb pos par ?_ lower
  intro he hb hp
  rcases edge he hb hp with many|small
  · exact .inl many
  right
  intro stop
  change ∀ x ∈ G.U 4, P.output x = 0 at stop
  rcases small with both|near|diag
  · by_contra nz
    have t := G.detects (2*e-b) (by omega) (by omega) _ G.start nz
    exact nz (vanishes P h bad _ t _ _ stop both)
  · exact Binary.root_elimination P _ _ two bad stop near
  · exact Binary.opposite_columns P h bad _ stop diag

theorem all_residue_degrees (two : (1 : K)+1 = 0) (h : Shallow P)
    (G : Data P 2 1 p k R) (μ : Nat) (par : p < 2)
    (small : p = 0 → (∀ x : k, x = 0 ∨ x = 1) → Small G)
    (lower : ∀ i, μ ≤ P.nullity i) : μ = 0 := by
  apply uniform two h G μ (by decide) (by decide) par _ lower
  intro _ _ hp
  by_cases ex : ∃ v : k, v ≠ 0 ∧ v ≠ 1
  · exact .inl ex
  exact .inr (small hp (fun x => by by_contra! hn; exact ex ⟨x,hn⟩))

end NumberFieldTwoTorsionV7.Residue
