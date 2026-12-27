import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace UniformLangHeight.PolarizedDescent

variable {G : Type*} [AddCommGroup G]

/-- The subgroup family consists of the geometric algebraic subgroups. -/
def Generates (alg : AddSubgroup G → Prop) (S : Set G) : Prop :=
  ∀ J, alg J → S ⊆ (J : Set G) → J = ⊤

def StableComparison (stable H A : ℝ) : Prop := stable ≤ A*H

/-- The trace estimate for the Néron lattices after semistable extension.
The second discriminant is the increment over the base. -/
def BaseChange (g : ℕ) (stable unstable different : ℝ) : Prop :=
  unstable - stable ≤ (g:ℝ)*different

/-- The coordinates of the marked model and the images of the generators
determine a field over which the original variety is semistable. -/
def MarkedExtension (H t D different : ℝ) : Prop := different ≤ D*max H t

theorem traceBudget {g : ℕ} {s f δ H t A D C : ℝ}
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hc : 1 ≤ C) (ht : 0 ≤ t)
    (hs : StableComparison s H A) (hb : BaseChange g s f δ)
    (hm : MarkedExtension H t D δ) (h : H ≤ C*t) :
    f ≤ (A+g*D)*C*t := by
  have hmax : max H t ≤ C*t := max_le h (by nlinarith)
  have hu := mul_le_mul_of_nonneg_left
    (hm.trans (mul_le_mul_of_nonneg_left hmax hd)) (Nat.cast_nonneg (α := ℝ) g)
  unfold BaseChange at hb
  linarith only [hb,hu,hs.trans (mul_le_mul_of_nonneg_left h ha)]

variable {A : Type*} [AddCommGroup A]

def jointImage (ι : Fin 8 → A →+ G) (S : Set A) : Set G :=
  {y | ∃ i, ∃ x ∈ S, ι i x = y}

/-- Algebraic inverse images, and surjectivity of the sum of the eight maps. -/
def ZarhinMaps (alg : AddSubgroup A → Prop) (geo : AddSubgroup G → Prop)
    (ι : Fin 8 → A →+ G) : Prop :=
  (∀ J, geo J → ∀ i, alg (J.comap (ι i))) ∧
  Function.Surjective (fun x : Fin 8 → A => ∑ i, ι i (x i))

theorem jointGeneration {alg : AddSubgroup A → Prop} {geo : AddSubgroup G → Prop}
    {ι : Fin 8 → A →+ G} {S : Set A} (hm : ZarhinMaps alg geo ι)
    (hd : Generates alg S) : Generates geo (jointImage ι S) := by
  intro J hj hs
  have hall (i : Fin 8) : J.comap (ι i) = ⊤ :=
    hd _ (hm.1 J hj i) fun x hx => hs ⟨i,x,hx,rfl⟩
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := hm.2 y
  apply J.sum_mem
  intro i _
  change x i ∈ J.comap (ι i)
  rw [hall]
  exact AddSubgroup.mem_top _

def Pullback (ι : Fin 8 → A →+ G) (q : A → ℝ) (p : G → ℝ)
    (R : AddSubgroup A) (T : AddSubgroup G) (e : ℝ) : Prop :=
  ∀ i x, x ∈ R → ι i x ∈ T ∧ p (ι i x) = e*q x

theorem jointBound {ι : Fin 8 → A →+ G} {S : Set A} {q : A → ℝ}
    {p : G → ℝ} {R : AddSubgroup A} {T : AddSubgroup G} {e t : ℝ}
    (hp : Pullback ι q p R T e) (he : 0 ≤ e)
    (hs : ∀ x ∈ S, x ∈ R ∧ q x ≤ t) :
    ∀ y ∈ jointImage ι S, y ∈ T ∧ p y ≤ e*t := by
  rintro _ ⟨i,x,hx,rfl⟩
  obtain ⟨hr,hq⟩ := hs x hx
  exact ⟨(hp i x hr).1,(hp i x hr).2.le.trans (mul_le_mul_of_nonneg_left hq he)⟩

theorem componentHeight {m M : ℕ} {u w c : ℝ} (hm : m ≤ M) (hu : 0 ≤ u)
    (hq : w = (m:ℝ)^2*u) (hc : c ≤ w) : c ≤ (M:ℝ)^2*u := by
  refine hc.trans (hq.le.trans ?_)
  gcongr

theorem productObstruction (c : ℝ) (hc : 0 < c) (u : ℝ) :
    ∃ n : ℕ, u < c*n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (u/c)
  exact ⟨n,by simpa [mul_comm] using (div_lt_iff₀ hc).mp hn⟩

end UniformLangHeight.PolarizedDescent

#print axioms UniformLangHeight.PolarizedDescent.traceBudget
#print axioms UniformLangHeight.PolarizedDescent.jointGeneration
#print axioms UniformLangHeight.PolarizedDescent.jointBound
#print axioms UniformLangHeight.PolarizedDescent.componentHeight
#print axioms UniformLangHeight.PolarizedDescent.productObstruction
