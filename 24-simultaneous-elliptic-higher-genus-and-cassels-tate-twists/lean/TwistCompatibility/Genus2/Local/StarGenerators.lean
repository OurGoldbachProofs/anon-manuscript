import TwistCompatibility.Genus2.Local.StarDivisors

noncomputable section
namespace TwistCompatibility.Genus2.Local.Star

open Module LinearMap Family
local notation "𝔹" => ZMod 2

variable {I : Pairs} {n : Fin 3 → ℕ} {c : RootData} {a ε : 𝔹}

/-- A formal signature in a degree-two extension, with no close direction. -/
def unitSignature (n : Fin 3 → ℕ) (c : RootData) (a : 𝔹)
    {u : V} (hu : u ∈ weil.orthogonal (pairSpan I)) : Point I n c a where
  e := 1
  f := 2
  pos_e := by decide
  pos_f := by decide
  m := 0
  u := binary u
  w := 0
  productVal := by simp
  productUnit := by
    have he : ∑ k, binary u k = 0 := even_binary u
    rw [he,Nat.cast_ofNat,show (2 : 𝔹) = 0 by decide,zero_mul]
  close := by simp
  depth := by simp
  shallow := by
    intro i hi _
    have h := pair_test i (canon u)
    rw [cut_canon,(perp_iff I u).mp hu i hi] at h
    exact CharTwo.add_eq_zero.mp h.symm
  outer := by simp

def singleton (P : Point I n c a) (he : Point.degree [P] = 0) : Divisor I n c a where
  terms := [P]
  pole := false
  single := by simp
  even := fun _ => he

theorem singleton_mem (P : Point I n c a) (he : Point.degree [P] = 0)
    (x : EvenWords) (hx : P.signs = x.val) :
    (cut P.valWord,cut x) ∈ envelope I n c a := by
  apply Submodule.subset_span
  right
  refine ⟨singleton P he,?_⟩
  have hu : (singleton P he).unitWord = x := by
    apply Subtype.ext
    funext k
    simp [Divisor.unitWord,Divisor.correction,singleton,hx]
  rw [Divisor.image,hu]
  simp [singleton]

theorem fixed_mem (n : Fin 3 → ℕ) (c : RootData) (a : 𝔹)
    {u : V} (hu : u ∈ weil.orthogonal (pairSpan I)) : (0,u) ∈ envelope I n c a := by
  let P := unitSignature n c a hu
  have he : Point.degree [P] = 0 := by
    simp [P,unitSignature,Point.degree,show (2 : 𝔹) = 0 by decide]
  have hx : P.signs = (canon u).val := by
    funext k
    simp [P,Point.signs,unitSignature,canon]
  have hv : P.valWord = 0 := by
    apply Subtype.ext
    funext k
    simp [P,Point.valWord,unitSignature]
  have hr := singleton_mem P he (canon u) hx
  rwa [cut_canon,hv,map_zero] at hr

def atPair (i : Fin 3) : Fin 6 → ℕ :=
  fun k => if pairIndex k = i then 1 else 0

def offPair (c : RootData) (i : Fin 3) : Word :=
  fun k => if pairIndex k = i then 0 else c k (left i)

theorem atPair_even (i : Fin 3) : ∑ k, (atPair i k : 𝔹) = 0 := by
  fin_cases i <;> decide

theorem offPair_total {i : Fin 3} (hs : splitting c a i = 0) : ∑ k, offPair c i k = a := by
  have h := CharTwo.add_eq_zero.mp hs
  change a = outside c i (left i) at h
  simp only [offPair,pair_fiber,h,outside]

theorem offPair_equal (hc : reversed c ε) {i j : Fin 3} (hj : collision c j) :
    offPair c i (left j) = offPair c i (right j) := by
  rw [offPair,offPair,(pair_indices j).1,(pair_indices j).2]
  by_cases he : j = i
  · simp [he]
  have h : ¬ (left i = left j ∨ left i = right j) := by
    rw [← pair_fiber,(pair_indices i).1]
    exact Ne.symm he
  rw [ite_eq_right he,ite_eq_right he,outside_rows hc hj _ (not_or.mp h).1 (not_or.mp h).2]

/-- A formal split-direction signature with e = 2, f = 1 and depth one. -/
def splitSignature (hc : reversed c ε) (h : ∀ j ∈ I, collision c j)
    (hn : ∀ j ∈ I, 0 < n j) {i : Fin 3} (hi : i ∈ I) (hs : splitting c a i = 0) :
    Point I n c a where
  e := 2
  f := 1
  pos_e := by decide
  pos_f := by decide
  m := atPair i
  u := offPair c i
  w := 0
  productVal := atPair_even i
  productUnit := by rw [offPair_total hs,Nat.cast_one,one_mul]
  close := by
    intro k j hk hj _
    have hk' : pairIndex k = i := by by_contra hne; simp [atPair,hne] at hk
    have hj' : pairIndex j = i := by by_contra hne; simp [atPair,hne] at hj
    exact ⟨hk'.symm ▸ hi,hk'.trans hj'.symm⟩
  depth := by
    intro j hj
    have hp := hn j hj
    simp only [atPair,(pair_indices j).1,(pair_indices j).2,min_self]
    split <;> omega
  shallow := fun j hj _ => offPair_equal hc (h j hj)
  outer := by
    intro j _ ht k hl hr
    have ht' : j = i := by
      by_contra hne
      simp [atPair,(pair_indices j).1,(pair_indices j).2,hne] at ht
    subst j
    simp [offPair,pair_fiber,hl,hr]

theorem split_mem (hc : reversed c ε) (h : ∀ j ∈ I, collision c j)
    (hn : ∀ j ∈ I, 0 < n j) {i : Fin 3} (hi : i ∈ I) (hs : splitting c a i = 0) :
    (b i,0) ∈ envelope I n c a := by
  let P := splitSignature hc h hn hi hs
  have he : Point.degree [P] = 0 := by
    simp [Point.degree,P,splitSignature,show (2 : 𝔹) = 0 by decide]
  have hx : P.signs = (0 : EvenWords).val := by
    funext k
    simp [P,Point.signs,splitSignature,show (2 : 𝔹) = 0 by decide]
  have hv : P.coeff = Pi.single i 1 := by
    funext k
    simp [P,Point.coeff,splitSignature,atPair,(pair_indices k).1,Pi.single_apply]
  have hr := singleton_mem P he 0 hx
  rw [P.valuation,hv,map_zero] at hr
  simpa [combine_apply,Pi.single_apply] using hr

end TwistCompatibility.Genus2.Local.Star
