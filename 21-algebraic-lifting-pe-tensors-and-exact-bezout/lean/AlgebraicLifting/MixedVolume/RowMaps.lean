import AlgebraicLifting.MixedVolume.Slices

/-! # One homogeneous equation

At level n + eᵢ the new relations are the old ones plus u times the
whole space at n. The colon records the kernel before passing to the
quotient. -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open MvPolynomial

variable {ι K : Type} [Field K] {J W : Family ι K} {i : ι} {u g : MvPolynomial ι K}

def colonRow (W J : Family ι K) (i : ι) (u : MvPolynomial ι K) : Family ι K :=
  fun n => W n ⊓ (J (n + step i)).comap (LinearMap.mulLeft K u)

def addRow (W J : Family ι K) (i : ι) (u : MvPolynomial ι K) : Family ι K :=
  fun n => J n ⊔ if 0 < n i then (W (n - step i)).map (LinearMap.mulLeft K u) else ⊥

theorem mem_colon {n : ι →₀ ℕ} {p : MvPolynomial ι K} :
    p ∈ colonRow W J i u n ↔ p ∈ W n ∧ u * p ∈ J (n + step i) := Iff.rfl

theorem addRow_step (W J : Family ι K) (i : ι) (u : MvPolynomial ι K) (n : ι →₀ ℕ) :
    addRow W J i u (n + step i) = J (n + step i) ⊔ (W n).map (LinearMap.mulLeft K u) := by
  have hp : 0 < (n + step i) i := by simp [step]
  simp only [addRow,hp,↓reduceIte,add_tsub_cancel_right]

theorem mem_addRow_step {n : ι →₀ ℕ} {p : MvPolynomial ι K} :
    p ∈ addRow W J i u (n + step i) ↔
      ∃ q ∈ J (n + step i), ∃ r ∈ W n, q + u * r = p := by
  rw [addRow_step,Submodule.mem_sup]
  constructor
  · rintro ⟨q,hq,_,⟨r,hr,rfl⟩,e⟩
    exact ⟨q,hq,r,hr,e⟩
  rintro ⟨q,hq,r,hr,e⟩
  exact ⟨q,hq,_,⟨r,hr,rfl⟩,e⟩

theorem le_addRow (W J : Family ι K) (i : ι) (u : MvPolynomial ι K) : J ≤ addRow W J i u :=
  fun _ => le_sup_left

theorem mul_mem_addRow {n : ι →₀ ℕ} {p : MvPolynomial ι K} (hp : p ∈ W n) :
    u * p ∈ addRow W J i u (n + step i) :=
  mem_addRow_step.mpr ⟨0,Submodule.zero_mem _,p,hp,zero_add _⟩

theorem addRow_induction {n : ι →₀ ℕ} {p : MvPolynomial ι K}
    (h : p ∈ addRow W J i u n) {C : (ι →₀ ℕ) → MvPolynomial ι K → Prop}
    (base : ∀ n p, p ∈ J n → C n p)
    (sum : ∀ k q, q ∈ J (k + step i) → ∀ r ∈ W k, C (k + step i) (q + u * r)) :
    C n p := by
  by_cases hn : 0 < n i
  · rw [← pred_step hn] at h ⊢
    obtain ⟨q,hq,r,hr,rfl⟩ := mem_addRow_step.mp h
    exact sum _ _ hq _ hr
  simp only [addRow,ite_eq_right hn,sup_bot_eq] at h
  exact base _ _ h

variable {P : ι → Poly ι}

theorem Stable.colon (hw : Stable P W) (hj : Stable P J) (i : ι) (u : MvPolynomial ι K) :
    Stable P (colonRow W J i u) := by
  intro j g hg n p hp
  rw [mem_colon] at hp ⊢
  refine ⟨hw j g hg n p hp.1,?_⟩
  rw [mul_left_comm,add_right_comm]
  exact hj j g hg _ _ hp.2

theorem Stable.addRow_le (hw : Stable P W) (hle : J ≤ W) (hu : u ∈ slice K (P i).body) :
    addRow W J i u ≤ W := by
  intro n p hp
  exact addRow_induction hp (C := fun n p => p ∈ W n) (fun n _ h => hle n h)
    (fun k _ hq r hr => (W _).add_mem (hle _ hq) (hw i u hu k r hr))

theorem Stable.extend (hw : Stable P W) (hj : Stable P J) (i : ι) (u : MvPolynomial ι K) :
    Stable P (addRow W J i u) := by
  intro j g hg n p hp
  refine addRow_induction hp (C := fun n p => g*p ∈ addRow W J i u (n + step j))
    (fun n p h => le_addRow _ _ _ _ _ (hj j g hg n p h)) ?_
  · intro k q hq r hr
    rw [mul_add,mul_left_comm g u,add_right_comm]
    refine mem_addRow_step.mpr ⟨g*q,?_,g*r,hw j g hg k r hr,rfl⟩
    rw [add_right_comm]
    exact hj j g hg _ q hq

def RegularAt (W J : Family ι K) (i : ι) (g : MvPolynomial ι K) (n : ι →₀ ℕ) :=
  ∀ p ∈ W n, g * p ∈ J (n + step i) → p ∈ J n

def FilterRegular (W J : Family ι K) (i : ι) (g : MvPolynomial ι K) :=
  ∃ N : ℕ, ∀ n : ι →₀ ℕ, N ≤ n i → RegularAt W J i g n

/-- Split the quotient into the image of u and the quotient by u.
Regularity on both pieces implies regularity one degree later. -/
theorem regular_extension (hwJ : Stable P W) (hj : Stable P J) (hg : g ∈ slice K (P i).body)
    (hc : FilterRegular W (colonRow W J i u) i g)
    (ha : FilterRegular W (addRow W J i u) i g) :
    FilterRegular W J i g := by
  obtain ⟨A,hA⟩ := hc
  obtain ⟨D,hD⟩ := ha
  refine ⟨max A D + 1,fun n hn => ?_⟩
  have he : n - step i + step i = n := pred_step (by omega)
  have ht := hD n (by omega)
  have hk := hA (n - step i) (by rw [Finsupp.tsub_apply,step,Finsupp.single_eq_same]; omega)
  rw [← he] at ht ⊢
  intro p hp hm
  obtain ⟨q,hq,r,hr,rfl⟩ := mem_addRow_step.mp (ht _ hp (le_addRow _ _ _ _ _ hm))
  have hgr : g * (u * r) ∈ J (n - step i + step i + step i) := by
    rw [mul_add] at hm
    exact ((J _).add_mem_iff_right (hj i g hg _ _ hq)).mp hm
  rw [mul_left_comm] at hgr
  have hw : g * r ∈ W (n - step i + step i) := by
    exact hwJ i g hg _ _ hr
  exact (J _).add_mem hq (mem_colon.mp (hk r hr (mem_colon.mpr ⟨hw,hgr⟩))).2

end AlgebraicLifting.MixedVolume
