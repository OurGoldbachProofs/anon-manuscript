module
public import LorentzianMatroidExpansion.MixedForms

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {A : Kernel I}

theorem edge_exchange (hs : Symm A) (hn : ∀ i j, 0 ≤ A i j) (hp : OnePos A)
    {i x y z : I} (hi : 0 < A i x) (hy : 0 < A y z) : 0 < A y x ∨ 0 < A z x := by
  by_contra! bad
  have h1 := le_antisymm bad.1 (hn y x)
  have h2 := le_antisymm bad.2 (hn z x)
  let u := (1:ℝ) • point y + (1:ℝ) • point z
  have hu : 0 < form A u u := by
    unfold u
    rw [hs.expand]
    simp only [form_point]
    linarith only [hy, hn y y, hn z z]
  have e : form A (point x) u = 0 := by
    rw [hs.flip]
    simp [u, form_left, form_point, h1, h2, -one_smul]
  let a := form A u u
  let b := form A (point i) u
  let t := (b^2 + 1) / (a * A i x)
  have ht : t * (a * A i x) = b^2 + 1 := div_mul_cancel₀ _ (mul_pos hu hi).ne'
  have q := hp u ((1:ℝ) • point i + t • point x) hu
  rw [hs.expand 1 t,hs.flip u ((1:ℝ) • point i + t • point x), form_left A 1 t,e,form_point,form_point,form_point] at q
  change 0 < a at hu
  change a * _ ≤ (1*b + t*0)^2 at q
  nlinarith only [q, ht, mul_nonneg hu.le (hn i i),
    mul_nonneg hu.le (mul_nonneg (sq_nonneg t) (hn x x)), sq_nonneg b]

variable {d : ℕ} {p : Table I}

theorem Good.coord (h : Good (d+1) p) (i : I) : Good d (slot p i) := by
  rw [← deriv_point]
  exact h.deriv (by intro j; simp [point]; split <;> norm_num)

theorem Good.test (h : Good d p) (s : Multiset I) (hs : s.card + 2 = d) :
    OnePos (hess p s) := by
  subst d
  induction s using Multiset.induction_on generalizing p with
  | empty => exact h [] (by simp) (by simp)
  | cons i s ih =>
    have e : hess p (i ::ₘ s) = hess (slot p i) s := by
      funext a b
      unfold hess slot
      rw [Multiset.cons_swap i a, Multiset.cons_swap i b]
    rw [e]
    apply ih
    rw [Multiset.card_cons] at h
    exact h.coord i

omit [DecidableEq I] in
theorem deriv_support (hp : NN p) (T : I → Prop) [DecidablePred T] (s : Multiset I) :
    0 < deriv (fun a => if T a then 1 else 0) p s ↔ ∃ i, T i ∧ 0 < p (i ::ₘ s) := by
  simp only [deriv, ite_mul, zero_mul, one_mul]
  rw [sum_pos_iff_of_nonneg (by intro i _; split; exact hp _; exact le_rfl)]
  simp only [mem_univ, true_and]
  exact exists_congr fun i => by split <;> simp_all

theorem push_support (hp : NN p) (hg : Good (d+1) p)
    (ih : ∀ q : Table I, NN q → Good d q → MConvex d q)
    (r t : Multiset I) (hr : r.card + 1 = d) (ht : t.card = d+1)
    (h : 0 < p t) (T : I → Prop) [DecidablePred T]
    (hT : ∀ j ∈ t, T j) {i a : I} (hi : i ∉ t) (ha : T a) (he : 0 < p (a ::ₘ i ::ₘ r)) :
    ∃ y z, y ∈ t ∧ T z ∧ 0 < p (z ::ₘ y ::ₘ r) := by
  let v : Vec I := fun i => if T i then 1 else 0
  have hv : ∀ i, 0 ≤ v i := by intro i; unfold v; split <;> norm_num
  obtain ⟨b,hb⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < t.card by omega)
  obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem hb
  have u : 0 < deriv v p (i ::ₘ r) := (deriv_support hp T _).mpr ⟨a,ha,he⟩
  have w : 0 < deriv v p s := (deriv_support hp T _).mpr ⟨b,hT b hb,h⟩
  have hn : i ∉ s := fun e => hi (Multiset.mem_cons_of_mem e)
  obtain ⟨y,hy,hh⟩ := ih _ (hp.deriv hv) (hg.deriv hv) r s i hr
    (by simpa using ht) u w (by simp [Multiset.count_eq_zero_of_notMem hn])
  obtain ⟨z,hz,he⟩ := (deriv_support hp T _).mp hh
  exact ⟨y,z,Multiset.mem_cons_of_mem (Multiset.count_pos.mp (Nat.zero_lt_of_lt hy)),hz,he⟩

theorem Good.exchange (hg : Good d p) (hp : NN p) : MConvex d p := by
  induction d generalizing p with
  | zero => intro s t i hs; omega
  | succ d ih =>
    intro s t i hs ht hi h hi'
    by_cases common : ∃ x, x ∈ s ∧ x ∈ t
    · obtain ⟨x,hx,hy⟩ := common
      obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem hx
      obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem hy
      rw [Multiset.cons_swap] at hi
      obtain ⟨j,hj,ez⟩ := ih (hg.coord x) (fun _ => hp _) r u i
        (by simpa using hs) (by simpa using ht) hi h
        (by simpa [Multiset.count_cons] using hi')
      exact ⟨j, by simpa [Multiset.count_cons] using hj, by rw [Multiset.cons_swap]; exact ez⟩
    push Not at common
    have no (j : I) (hj : j ∈ t) : s.count j = 0 :=
      Multiset.count_eq_zero_of_notMem (fun e => common j e hj)
    have ni : i ∉ t := fun e => (Nat.not_lt_of_ge hi') (by rw [no i e]; exact Multiset.count_pos.mpr e)
    by_cases emp : s = 0
    · subst s
      obtain ⟨j,hj⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < t.card by omega)
      obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem hj
      have er : r = 0 := Multiset.card_eq_zero.mp (by simp at hs ht; omega)
      subst r
      exact ⟨j,by simp,h⟩
    obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr emp)
    obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem hx
    have go := push_support hp hg (fun _ hq h' => ih h' hq) r t (by simpa using hs) ht h
    rw [Multiset.cons_swap] at hi
    obtain ⟨y,z,hy,_,hz⟩ := go (fun _ => True) (fun _ _ => trivial) ni trivial hi
    have pair : ∃ u w, u ∈ t ∧ w ∈ t ∧ 0 < p (w ::ₘ u ::ₘ r) := by
      by_cases k : z ∈ t
      · exact ⟨y,z,hy,k,hz⟩
      rw [Multiset.cons_swap] at hz
      exact go (· ∈ t) (fun _ h' => h') k hy hz
    obtain ⟨u,w,hu,hw,huv⟩ := pair
    rw [Multiset.cons_swap] at hi
    have good (j : I) (hj : j ∈ t) : (x ::ₘ r).count j < t.count j :=
      by rw [no j hj]; exact Multiset.count_pos.mpr hj
    rcases edge_exchange (hsymmetric p r) (fun _ _ => hp _)
        (hg.test r (by simpa using hs)) (i := i) (x := x) (y := w) (z := u) hi huv with e|e
    · exact ⟨w,good w hw,e⟩
    exact ⟨u,good u hu,e⟩

theorem lorentzian_iff : Lorentzian d p ↔ NN p ∧ Good d p :=
  ⟨fun hp => ⟨hp.nn,hp.good⟩, fun ⟨hn,h⟩ => ⟨hn,h.exchange hn,h.test⟩⟩

theorem Lorentzian.direction (hp : Lorentzian (d+1) p) {v : Vec I} (hv : ∀ i, 0 ≤ v i) :
    Lorentzian d (deriv v p) :=
  lorentzian_iff.mpr ⟨hp.nn.deriv hv,hp.good.deriv hv⟩

end LorentzianMatroidExpansion
