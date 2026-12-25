import AlgebraicLifting.Intersection.GradedRing

/-! # Uniform subtraction of powers of a vertex -/
noncomputable section
namespace AlgebraicLifting.Intersection.Graded
open MvPolynomial MixedVolume Finset
open scoped Pointwise

variable {β ι K : Type} [Fintype β] [Field K] (P : β → MixedVolume.Poly ι)

theorem body_single (j : β) (N : ℕ) :
    body P (Finsupp.single j N) = (N : ℝ) • (P j).body := by
  classical
  rw [body, sum_eq_single j, Finsupp.single_eq_same]
  · intro i _ h
    rw [Finsupp.single_eq_of_ne h, Nat.cast_zero, Set.zero_smul_set (P i).nonempty]
  · simp

theorem peel_power (j : β) (N : ℕ) (m : β →₀ ℕ)
    {x : ι → ℕ} (hx : embed x ∈ body P (m + Finsupp.single j (N * ((P j).verts.card + 1)))) :
    ∃ v ∈ (P j).verts, ∃ y : ι → ℕ, x = N • v + y ∧
      embed y ∈ body P (m + Finsupp.single j (N * (P j).verts.card)) := by
  rw [body_add, body_single] at hx
  obtain ⟨d,hd,_,hpart,he⟩ := Set.mem_add.mp hx
  obtain ⟨u,hu,rfl⟩ := Set.mem_smul_set.mp hpart
  let c := (P j).verts.card
  obtain ⟨v,hv,r,hr,heq⟩ := (P j).peel c le_rfl
    (Set.smul_mem_smul_set (a := ((c:ℝ)+1)) hu)
  have ht : d + (N : ℝ) • r ∈ body P (m + Finsupp.single j (N*c)) := by
    rw [body_add, body_single, Nat.cast_mul, mul_smul]
    exact Set.add_mem_add hd (Set.smul_mem_smul_set hr)
  have hnv : embed (N • v) = (N : ℝ) • embed v := by
    ext; simp [embed]
  have ee : embed (N • v) + (d + (N : ℝ) • r) = embed x := by
    rw [← he, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_smul, hnv]
    change _ = d + (N : ℝ) • (((c:ℝ)+1) • u)
    rw [heq, smul_add]
    abel
  have hl : N • v ≤ x := by
    have hle : embed (N • v) ≤ embed x := by
      rw [← ee]; exact le_add_of_nonneg_right (Set.mem_Ici.mp (body_nonneg P _ ht))
    exact fun k => Nat.cast_le.mp (hle k : ((N • v) k : ℝ) ≤ x k)
  refine ⟨v,hv,x - N • v,(add_tsub_cancel_of_le hl).symm,?_⟩
  have := congrArg embed (add_tsub_cancel_of_le hl)
  rw [embed_add] at this
  rwa [add_left_cancel (this.trans ee.symm)]

variable [Fintype ι]

theorem ray_pow_val (j : β) (v : (P j).verts) (N : ℕ) :
    (↑(ray P K j v ^ N) : Ambient β ι K) =
      monomial (Finsupp.single j N) (atom K (N • v.val)) := by
  induction N with
  | zero =>
    simp [atom, Core.term, monomial_zero', show (Finsupp.equivFunOnFinite.symm (0 : ι → ℕ)) = 0 by ext; simp]
  | succ n ih =>
    rw [pow_succ, Subalgebra.coe_mul, ih, Finsupp.single_add, succ_nsmul, atom_add]
    exact monomial_mul_monomial ..

theorem peel_dvd (j : β) (N : ℕ) {n : β →₀ ℕ} (hn : N * ((P j).verts.card+1) ≤ n j)
    {x : ι → ℕ} (hx : embed x ∈ body P n) :
    ∃ (v : (P j).verts) (y : ι → ℕ) (hy : embed y ∈ body P (n - Finsupp.single j N)),
      tag P (atom_mem K hx) = ray P K j v ^ N * tag P (atom_mem K hy) := by
  let c := (P j).verts.card
  let m := n - Finsupp.single j (N*(c+1))
  have he : m + Finsupp.single j (N*(c+1)) = n :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hn)
  obtain ⟨v,hv,y,heq,hy⟩ := peel_power P j N m (x := x) (by rw [he]; exact hx)
  have hn' : Finsupp.single j N + (m + Finsupp.single j (N*c)) = n := by
    conv_rhs => rw [← he, Nat.mul_add, Nat.mul_one, Finsupp.single_add]
    abel
  have hsub : n - Finsupp.single j N = m + Finsupp.single j (N*c) := by
    conv_lhs => rw [← hn', add_tsub_cancel_left]
  refine ⟨⟨v,hv⟩,y,hsub.symm ▸ hy,?_⟩
  apply Subtype.ext
  rw [Subalgebra.coe_mul, ray_pow_val]
  change monomial n (atom K x) = monomial _ (atom K (N • v)) *
    monomial (n - Finsupp.single j N) (atom K y)
  rw [monomial_mul_monomial, hsub, hn', heq, atom_add]

end AlgebraicLifting.Intersection.Graded
