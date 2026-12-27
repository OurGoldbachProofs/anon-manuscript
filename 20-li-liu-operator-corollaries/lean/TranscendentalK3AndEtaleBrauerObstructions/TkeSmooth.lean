import TranscendentalK3AndEtaleBrauerObstructions.TkeCoordinates

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Pencil
open Family Surface

variable {F : Type*} [Field F] [CharZero F] {c M r u v x y z : F}

/-- The two gradients in the diagonal coordinates, followed by the derivative
in the base direction. At a pole the first two gradients already have rank two. -/
def Rank (c M r s t D u v x y z : F) : Prop :=
  let L := labels c r
  let W := weights c r M u v x y z
  ∀ l m : F, (∀ i, W i ≠ 0 → l*A s t (L i)+m*B s t (L i)=0) →
    D*(∑ i, (l+m*L i)*W i)=0 → l = 0 ∧ m = 0

theorem atPoles (hr : r^2=2) (hc : c=3 ∨ c= -2) (hm : M ≠ 0)
    (p : Equations c M 1 0 u v x y z) (nz : Nonzero u v x y z) :
    Rank c M r 1 0 0 u v x y z := by
  have h : Good (labels c r) := by
    rcases hc with rfl|rfl
    · exact goodOdd hr
    exact goodEven hr
  obtain ⟨e,f⟩ := (diagonal hr hc M u v x y z 1 0).mp p
  intro l m grad _
  by_contra no
  exact poles (W := weights c r M u v x y z) (l := l) (m := m) h
    ⟨.inl one_ne_zero,not_and_or.mp no,active hr hc hm nz,e,f,grad⟩

theorem regular (hr : r^2=2) (hc : c=3 ∨ c= -2) (hm : M ≠ 0)
    {a b T : F} (e : b^2=a^3+a) (ha : a ≠ 0) (et : T*a=a^2+10*a+1)
    (p : Equations c M (a^2+10*a+1) a u v x y z) (nz : Nonzero u v x y z) :
    Rank c M r T 1 (b*(2*a+10-T)) u v x y z := by
  have h : Good (labels c r) := by
    rcases hc with rfl|rfl
    · exact goodOdd hr
    exact goodEven hr
  have s : Equations c M T 1 u v x y z := by
    rw [← et] at p
    unfold Equations at p ⊢
    dsimp only at p ⊢
    constructor
    · apply (mul_eq_zero.mp (show a*_ = (0:F) from ?_)).resolve_left ha
      linear_combination p.1
    · apply (mul_eq_zero.mp (show a*_ = (0:F) from ?_)).resolve_left ha
      linear_combination p.2
  obtain ⟨f,g⟩ := (diagonal hr hc M u v x y z T 1).mp s
  intro l m grad d
  by_contra no
  exact noCritical (W := weights c r M u v x y z) (l := l) (m := m) h e ha et
    ⟨.inr one_ne_zero,not_and_or.mp no,active hr hc hm nz,f,g,grad⟩ d

open scoped Classical in
def Smooth (M : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (r : K), r^2=2 →
    ∀ (P : Option (K × K)), Base P →
    ∀ u v x y z : K, Equations (mode M) (M:K) (parameter P).1 (parameter P).2 u v x y z →
    Nonzero u v x y z →
    (if (parameter P).2 = 0 then Rank (mode M) (M:K) r 1 0 0 u v x y z else
      ∃ a b T, P = some (a,b) ∧ T*a=a^2+10*a+1 ∧
        Rank (mode M) (M:K) r T 1 (b*(2*a+10-T)) u v x y z)

theorem smooth {L : List ℕ} (f : Factors L) : Smooth L.prod := by
  intro K _ _ r hr P e u v x y z p nz
  have m : (L.prod:K) ≠ 0 := Nat.cast_ne_zero.mpr f.nonzero
  have hc : (mode L.prod:K)=3 ∨ (mode L.prod:K)= -2 := by
    rcases Nat.even_or_odd L.length with g|g
    · exact .inr (evenMode f g)
    exact .inl (oddMode f g)
  cases P with
  | none =>
    simp only [parameter,↓reduceIte]
    exact atPoles hr hc m p nz
  | some q =>
    obtain ⟨a,b⟩ := q
    simp only [parameter] at p ⊢
    by_cases ha : a = 0
    · simp only [ha,↓reduceIte]
      simp only [ha,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at p
      exact atPoles hr hc m p nz
    · simp only [ha,↓reduceIte]
      have ht := div_mul_cancel₀ (a^2+10*a+1) ha
      exact ⟨a,b,_,rfl,ht,regular hr hc m e ha ht p nz⟩

end Pencil
end TranscendentalK3AndEtaleBrauerObstructions
