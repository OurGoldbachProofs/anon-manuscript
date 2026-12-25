import NumberFieldTwoTorsion.Reciprocity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace NumberFieldTwoTorsion
namespace Minors

variable {K X : Type} [Field K] [CharP K 2] [AddCommGroup X] [Module K X]
abbrev Form (K X : Type) [Field K] [AddCommGroup X] [Module K X] := X →ₗ[K] K

def minor (a b : Form K X) (x y : X) : K := a x * b y + a y * b x

/-- The two torsion differences give the same row f. The other row g is
obtained from the difference of the two point rows, modulo f. -/
theorem four_minors (a b f g m : Form K X) (t : K) (x y : X) :
    let n := m + g + t • f
    minor f g x y = minor a m x y + minor (a + f) m x y +
      minor b n x y + minor (b + f) n x y := by
  simp only [minor, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  grind

def Separates (S : Submodule K X) (f g : Form K X) : Prop :=
  ∀ z ∈ S, f z = 0 → g z = 0 → z = 0

variable (S : Submodule K X) (f g : Form K X) (x y : X)

theorem separate_of_minor (hs : Separates S f g)
    (hx : x ∈ S) (hy : y ∈ S) (hfx : f x = 1) (hfy : f y = 0)
    (hgx : g x = 0) (hgy : g y = 1) (a b : Form K X)
    (hn : minor a b x y ≠ 0) : Separates S a b := by
  intro z hz ha hb
  have hzero : z - (f z • x + g z • y) = 0 := by
    apply hs _ (S.sub_mem hz (S.add_mem (S.smul_mem _ hx) (S.smul_mem _ hy)))
    · simp [hfx, hfy]
    · simp [hgx, hgy]
  have eq := sub_eq_zero.mp hzero
  have rep (l : Form K X) : l z = f z * l x + g z * l y := by
    exact (congrArg l eq).trans (by simp)
  have hf : minor a b x y * f z = 0 := by
    calc
      _ = (f z * a x + g z * a y) * b y + (f z * b x + g z * b y) * a y := by
        unfold minor
        grind
      _ = 0 := by rw [← rep, ← rep, ha, hb]; simp
  have hg : minor a b x y * g z = 0 := by
    calc
      _ = (f z * a x + g z * a y) * b x + (f z * b x + g z * b y) * a x := by
        unfold minor
        grind
      _ = 0 := by rw [← rep, ← rep, ha, hb]; simp
  exact hs z hz ((mul_eq_zero.mp hf).resolve_left hn) ((mul_eq_zero.mp hg).resolve_left hn)

/-- Replace a successful pair of virtual equations by two equations from
one local condition. Here S is the kernel of all the other rows. -/
theorem replace_pair (hs : Separates S f g)
    (hx : x ∈ S) (hy : y ∈ S) (hfx : f x = 1) (hfy : f y = 0)
    (hgx : g x = 0) (hgy : g y = 1)
    (a b m : Form K X) (t : K) :
    let n := m + g + t • f
    Separates S a m ∨ Separates S (a + f) m ∨
      Separates S b n ∨ Separates S (b + f) n := by
  intro n
  have h := four_minors a b f g m t x y
  have hu : minor f g x y = 1 := by simp [minor, hfx, hfy, hgx, hgy]
  change minor f g x y = minor a m x y + minor (a + f) m x y + minor b n x y + minor (b + f) n x y at h
  rw [hu] at h
  have sep := separate_of_minor S f g x y hs hx hy hfx hfy hgx hgy
  by_contra! hn
  have van (u v : Form K X) (hno : ¬Separates S u v) : minor u v x y = 0 :=
    by_contra fun hne => hno (sep u v hne)
  rw [van _ _ hn.1, van _ _ hn.2.1, van _ _ hn.2.2.1, van _ _ hn.2.2.2] at h
  simp at h

end Minors
end NumberFieldTwoTorsion
