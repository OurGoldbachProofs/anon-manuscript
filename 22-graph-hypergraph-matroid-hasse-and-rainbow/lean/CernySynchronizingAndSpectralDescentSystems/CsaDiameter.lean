import CernySynchronizingAndSpectralDescentSystems.CsaQuotient

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

variable {G P L : Type} [Group G] [Fintype G] {A : DFA G L}

def translationLetters (A : DFA G L) : Set G :=
  {g | ∃ a, ∀ x, A.step a x = g*x}

noncomputable def ball (A : DFA G L) (k : ℕ) : Finset G := by
  classical
  exact Finset.univ.filter (fun g => ∃ w, List.length w ≤ k ∧ ∀ x, act A w x = g*x)

theorem in_ball (A : DFA G L) (k : ℕ) (g : G) :
    g ∈ ball A k ↔ ∃ w, List.length w ≤ k ∧ ∀ x, act A w x = g*x := by
  classical
  simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and]

theorem ball_one (A : DFA G L) (k : ℕ) : (1 : G) ∈ ball A k :=
  (in_ball _ _ _).mpr ⟨[],Nat.zero_le _,by intro x; simp [act]⟩

theorem ball_mono {i j : ℕ} (h : i ≤ j) : ball A i ⊆ ball A j := by
  intro x hx
  obtain ⟨w,hw,he⟩ := (in_ball _ _ _).mp hx
  exact (in_ball _ _ _).mpr ⟨w,hw.trans h,he⟩

theorem ball_mul {g h : G} {i j : ℕ} (hg : g ∈ ball A i) (hh : h ∈ ball A j) :
    g*h ∈ ball A (j+i) := by
  obtain ⟨u,hu,eu⟩ := (in_ball _ _ _).mp hg
  obtain ⟨w,hw,ew⟩ := (in_ball _ _ _).mp hh
  refine (in_ball _ _ _).mpr ⟨w++u,by rw [List.length_append]; omega,?_⟩
  intro x
  rw [act_append,ew,eu,mul_assoc]

theorem letter_ball {g : G} (hg : g ∈ translationLetters A) : g ∈ ball A 1 := by
  obtain ⟨a,ha⟩ := hg
  exact (in_ball _ _ _).mpr ⟨[a],le_refl _,ha⟩

theorem ball_grow [DecidableEq G] (gen : Subgroup.closure (translationLetters A) = ⊤) {i : ℕ}
    (hn : (ball A i).card < Fintype.card G) : (ball A i).card < (ball A (i+1)).card := by
  by_contra! h
  let B := ball A i
  have he : B = ball A (i+1) := Finset.eq_of_subset_of_card_le (ball_mono (Nat.le_succ _)) h
  have hall (g : G) : ∀ x ∈ B, g*x ∈ B := by
    have hg : g ∈ Subgroup.closure (translationLetters A) := by rw [gen]; exact Subgroup.mem_top _
    induction hg using Subgroup.closure_induction with
    | mem a ha =>
      intro x hx
      rw [he]
      exact ball_mul (letter_ball ha) hx
    | one => intro x hx; simpa using hx
    | mul a b _ _ ia ib => intro x hx; rw [mul_assoc]; exact ia _ (ib _ hx)
    | inv a _ ia =>
      have eq : B.image (fun x => a*x) = B := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro y hy
          obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
          exact ia _ hx
        · rw [Finset.card_image_of_injective _ (fun _ _ h' => mul_left_cancel h')]
      intro x hx
      obtain ⟨y,hy,hyx⟩ := Finset.mem_image.mp (show x ∈ B.image (fun x => a*x) from eq.symm ▸ hx)
      rw [← hyx]
      simpa using hy
  have full : B = Finset.univ := Finset.eq_univ_of_forall fun g => by
    simpa using hall g 1 (ball_one A i)
  exact hn.ne (full ▸ Finset.card_univ : B.card = Fintype.card G)

variable [Group P] [Fintype P] [DecidableEq P]

theorem lift_spread (π : G →* P) {d : ℕ}
    (lift : ∀ y, ∃ g ∈ ball A d, π g = y) {j b : ℕ}
    (hc : j * Fintype.card P < (ball A b).card) :
    (j+1) * Fintype.card P ≤ (ball A (b+d)).card := by
  obtain ⟨y,hy⟩ : ∃ y, j < ((ball A b).filter (fun x => π x = y)).card := by
    by_contra! hn
    have hh := Finset.card_le_mul_card_image_of_maps_to
      (s := ball A b) (f := π) (fun _ _ => Finset.mem_univ _) j (fun y _ => hn y)
    rw [Finset.card_univ] at hh
    exact hc.not_ge hh
  have all (z : P) : j+1 ≤ ((ball A (b+d)).filter (fun x => π x = z)).card := by
    obtain ⟨g,hg,he⟩ := lift (z*y⁻¹)
    apply le_trans hy
    apply Finset.card_le_card_of_injOn (fun x => g*x)
    · intro x hx
      obtain ⟨hb,hx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨ball_mul hg hb,by rw [map_mul,he,hx]; simp⟩
    · exact fun _ _ _ _ h => mul_left_cancel h
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun z _ => all z)
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,
    Finset.sum_card_fiberwise_eq_card_filter,Finset.mem_univ,Finset.filter_true,
    Nat.mul_comm (Fintype.card P)] using ht

theorem lift_diameter [DecidableEq G] (gen : Subgroup.closure (translationLetters A) = ⊤)
    (π : G →* P) {d k : ℕ} (lift : ∀ y, ∃ g ∈ ball A d, π g = y)
    (hs : Fintype.card G = k * Fintype.card P) :
    ∀ g : G, ∃ w, List.length w ≤ k*(d+1)-1 ∧ ∀ x, act A w x = g*x := by
  have step (j : ℕ) (hj : j ≤ k) : j * Fintype.card P ≤ (ball A (j*(d+1)-1)).card := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := ih (by omega)
      have hj' : j * Fintype.card P < (ball A (j*(d+1))).card := by
        rcases j with _|j
        · simpa using Finset.card_pos.mpr (show (ball A 0).Nonempty from ⟨1,ball_one _ _⟩)
        have hle : j.succ * Fintype.card P < Fintype.card G := by
          rw [hs]
          exact Nat.mul_lt_mul_of_pos_right hj Fintype.card_pos
        rcases eq_or_lt_of_le hh with eq|lt
        · rw [eq] at hle ⊢
          have h := ball_grow gen hle
          rwa [Nat.sub_add_cancel (by exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))] at h
        · exact lt.trans_le (Finset.card_le_card (ball_mono (Nat.sub_le _ _)))
      rw [Nat.succ_mul j (d+1),show j*(d+1)+(d+1)-1 = j*(d+1)+d by omega]
      exact lift_spread π lift hj'
  have he := step k le_rfl
  rw [← hs] at he
  have hf := (Finset.card_eq_iff_eq_univ _).mp ((Finset.card_le_univ _).antisymm he)
  intro g
  exact (in_ball _ _ _).mp (by rw [hf]; exact Finset.mem_univ _)

end CernySynchronizingAndSpectralDescentSystems
