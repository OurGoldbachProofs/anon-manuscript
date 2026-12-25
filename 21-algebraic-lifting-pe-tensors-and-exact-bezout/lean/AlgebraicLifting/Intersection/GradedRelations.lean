import AlgebraicLifting.Intersection.GradedHigh

/-! # Taking homogeneous components of the equation ideal -/
noncomputable section
namespace AlgebraicLifting.Intersection.Graded
open MixedVolume MvPolynomial Finset

variable {β ι γ K : Type} [Fintype β] [Field K]
    (P : β → MixedVolume.Poly ι) (e : γ → β) (f : γ → MvPolynomial ι K)

def relations (n : β →₀ ℕ) : Submodule K (MvPolynomial ι K) :=
  ⨆ i, if 0 < n (e i) then
    (piece P K (n - step (e i))).map (LinearMap.mulLeft K (f i)) else ⊥

theorem relation {n : β →₀ ℕ} (i : γ) {p : MvPolynomial ι K} (hp : p ∈ piece P K n) :
    f i * p ∈ relations P e f (n + step (e i)) := by
  apply Submodule.mem_iSup_of_mem i
  rw [ite_eq_left (by simp [step]), add_tsub_cancel_right]
  exact ⟨p,hp,rfl⟩

theorem push_in_piece {j : β} {u : MvPolynomial ι K}
    (hu : u ∈ MixedVolume.slice K (P j).body) {n : β →₀ ℕ} {p : MvPolynomial ι K}
    (hp : p ∈ piece P K n) : u*p ∈ piece P K (n + step j) := by
  rw [mul_comm]
  exact piece_mul P hp (by rw [piece_step]; exact hu)

theorem of_relations {n : β →₀ ℕ} {U : Submodule K (MvPolynomial ι K)}
    (h : ∀ i k, n = k + step (e i) → ∀ p ∈ piece P K k, f i * p ∈ U) :
    relations P e f n ≤ U := by
  apply iSup_le
  intro i
  split
  · rename_i hi
    rintro q ⟨p,hp,rfl⟩
    exact h i _ (pred_step hi).symm p hp
  exact bot_le

theorem push_relation {j : β} {u : MvPolynomial ι K}
    (hu : u ∈ MixedVolume.slice K (P j).body) (n : β →₀ ℕ)
    (p : MvPolynomial ι K) (hp : p ∈ relations P e f n) :
    u*p ∈ relations P e f (n + step j) := by
  have h : relations P e f n ≤ (relations P e f (n + step j)).comap (LinearMap.mulLeft K u) := by
    apply of_relations
    rintro i k rfl q hq
    change u * (f i * q) ∈ relations P e f (k + step (e i) + step j)
    rw [mul_left_comm, add_right_comm]
    exact relation P e f i (push_in_piece P hu hq)
  exact h hp

variable {P e f}
variable (hs : ∀ i, f i ∈ MixedVolume.slice K (P (e i)).body)

include hs in
theorem relations_le : relations P e f ≤ piece P K := by
  intro n
  apply of_relations
  rintro i k rfl p hp
  exact push_in_piece P (hs i) hp

def equations : Set (ring P K) :=
  Set.range fun i => row P (i := e i) (hs i)

theorem extract_factor (j : β) {u : MvPolynomial ι K}
    (hu : u ∈ MixedVolume.slice K (P j).body)
    (a : ring P K) (n : β →₀ ℕ) :
    (↑(a * row P hu) : Ambient β ι K).coeff n ∈
      (if 0 < n j then (piece P K (n-step j)).map (LinearMap.mulLeft K u) else ⊥ :
        Submodule K (MvPolynomial ι K)) := by
  rw [mul_comm, Subalgebra.coe_mul]
  change (monomial (step j) u * a.val).coeff n ∈ _
  rw [coeff_monomial_mul']
  have he : step j ≤ n ↔ 0 < n j := Finsupp.single_le_iff
  simp only [he]
  split
  · exact ⟨_,a.property _,rfl⟩
  exact Submodule.zero_mem _

theorem extract_relations [Fintype γ] (n : β →₀ ℕ) {a : ring P K}
    (ha : a ∈ Ideal.span (equations hs)) :
    (a.val : Ambient β ι K).coeff n ∈ relations P e f n := by
  obtain ⟨c,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp ha
  change ((ring P K).val (∑ i, c i * row P (hs i))).coeff n ∈ relations P e f n
  rw [map_sum, coeff_sum]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.mem_iSup_of_mem i (extract_factor (e i) (hs i) (c i) n)

theorem extract_insert [Fintype γ] {j : β} {u : MvPolynomial ι K}
    (hu : u ∈ MixedVolume.slice K (P j).body) (n : β →₀ ℕ) {p : MvPolynomial ι K}
    (hp : p ∈ piece P K (n + step j))
    (ha : tag P hp ∈ Ideal.span (insert (row P hu) (equations hs))) :
    p ∈ relations P e f (n+step j) ⊔ (piece P K n).map (LinearMap.mulLeft K u) := by
  classical
  obtain ⟨a,b,hb,eq⟩ := Ideal.mem_span_insert.mp ha
  have hr := extract_factor j hu a (n+step j)
  rw [ite_eq_left (by simp [step]), add_tsub_cancel_right] at hr
  have he := congrArg (fun t : ring P K => t.val.coeff (n + step j)) eq
  change (monomial (n+step j) p).coeff _ = (_ + b).val.coeff _ at he
  rw [coeff_monomial, ite_eq_left rfl, Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at he
  rw [he, add_comm _ (b.val.coeff _)]
  exact Submodule.add_mem_sup (extract_relations hs _ hb) hr

end AlgebraicLifting.Intersection.Graded
