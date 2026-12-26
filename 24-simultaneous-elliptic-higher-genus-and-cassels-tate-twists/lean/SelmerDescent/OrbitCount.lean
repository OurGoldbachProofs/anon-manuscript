import SelmerDescent.Classification
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.OrbitCount
open Finset Marked Classification

abbrev Cuts := Σ _ : ℕ, Σ _ : ℕ, ℕ
abbrev Code := Σ _ : ℕ, Cuts
abbrev Profile := ℕ × ℕ × ℕ × ℕ × ℕ

def cutsUpTo (s : ℕ) : Finset Cuts :=
  (range (s+1)).sigma fun i => (range (i+1)).sigma fun l => range (l+1)

def codes (N bound : ℕ) : Finset Code :=
  (range (min (N/2) bound + 1)).sigma fun t => cutsUpTo (N-2*t)

def decode (N : ℕ) (p : Code) : Profile :=
  let ⟨t,i,D,H⟩ := p
  (D,i-D+t,N-2*t-i+t,H,t)

def profiles (N bound : ℕ) := (codes N bound).image (decode N)

lemma mem_codes (N m t i D H : ℕ) :
    (⟨t,i,D,H⟩ : Code) ∈ codes N m ↔ t ≤ m ∧ 2*t ≤ N ∧ i ≤ N-2*t ∧ D ≤ i ∧ H ≤ D := by
  simp only [codes,cutsUpTo,mem_sigma,mem_range]; omega

theorem membership (N m D b c H t : ℕ) :
    (D,b,c,H,t) ∈ profiles N m ↔ t ≤ m ∧ ∃ X, label X N D b c H t := by
  rw [profiles,mem_image,realizes_iff]
  unfold Legal
  constructor
  · rintro ⟨⟨s,i,e,h⟩,a,r⟩
    rw [mem_codes] at a
    simp only [decode,Prod.mk.injEq] at r
    omega
  intro a
  refine ⟨⟨t,D+b-t,D,H⟩,(mem_codes _ _ _ _ _ _).mpr (by omega),?_⟩
  simp only [decode,Prod.mk.injEq]
  simp only [true_and,and_true]
  omega

theorem split_membership (N D b c H t : ℕ) :
    (D,b,c,H,t) ∈ profiles N 0 ↔
      ∃ X, label X N D b c H t ∧ Distributes X.A X.K (C X) := by
  rw [membership]
  constructor
  · rintro ⟨z,X,e⟩
    exact ⟨X,e,(split_iff _ ((realizes_iff ..).mp ⟨X,e⟩) e).mpr (by omega)⟩
  rintro ⟨X,e,a⟩
  exact ⟨le_of_eq ((split_iff _ ((realizes_iff ..).mp ⟨X,e⟩) e).mp a),X,e⟩

lemma cuts_card (s : ℕ) : (cutsUpTo s).card = (s+3).choose 3 := by
  have f (n : ℕ) : (∑ j ∈ range (n+1), (j+1)) = (n+2).choose 2 := by
    simpa only [Nat.choose_one_right] using Nat.sum_range_add_choose n 1
  simp only [cutsUpTo,card_sigma,card_range,f]
  exact Nat.sum_range_add_choose s 2

theorem count (N m : ℕ) :
    (profiles N m).card = ∑ t ∈ range (min (N/2) m + 1), (N-2*t+3).choose 3 := by
  have inj : Set.InjOn (decode N) (codes N m) := by
    rintro ⟨s,i,D,H⟩ hs ⟨t,r,E,G⟩ ht eq
    rw [mem_coe,mem_codes] at hs ht
    simp only [decode,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl,rfl⟩ : s = t ∧ i = r ∧ D = E ∧ H = G := by omega
    rfl
  rw [profiles,card_image_of_injOn inj,codes,card_sigma]
  simp only [cuts_card]

theorem split_count (N : ℕ) : (profiles N 0).card = (N+3).choose 3 := by
  simp [count]

theorem all_count (N : ℕ) :
    (profiles N N).card = ∑ t ∈ range (N/2+1), (N-2*t+3).choose 3 := by
  rw [count,min_eq_left (by omega : N/2 ≤ N)]

theorem low_genera :
    (profiles 2 2).card = 11 ∧ (profiles 2 0).card = 10 ∧
    (profiles 3 3).card = 24 ∧ (profiles 3 0).card = 20 ∧
    (profiles 4 4).card = 46 ∧ (profiles 4 0).card = 35 := by
  simp only [all_count,split_count]
  decide

end SelmerDescent.OrbitCount
