module

public import InterlacingAndEntropy.SpectralTwist
public import InterlacingAndEntropy.SpectralHamming

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Spectral
open Matrix Module Finset WithLp

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-! A triangle in each Cartesian direction obstructs a scalar square.
The weights may be arbitrary nonzero reals, even without symmetry. -/

variable (G : SimpleGraph V) (H : SimpleGraph W)
    (P : Matrix (V × W) (V × W) ℝ)

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
theorem cross_common {a b : V} {u v : W} (hab : G.Adj a b) (huv : H.Adj u v)
    (z : V × W) (hx : (G □ H).Adj (a,u) z) (hy : (G □ H).Adj z (b,v)) :
    z = (a,v) ∨ z = (b,u) := by
  obtain ⟨x,y⟩ := z
  simp only [SimpleGraph.boxProd_adj] at hx hy
  rcases hx with ⟨_, hu⟩ | ⟨_, ha⟩ <;> rcases hy with ⟨_, hv⟩ | ⟨_, hb⟩
  · exact (huv.ne (hu.trans hv)).elim
  · exact Or.inr (Prod.ext hb hu.symm)
  · exact Or.inl (Prod.ext ha.symm hv)
  · exact (hab.ne (ha.trans hb)).elim

theorem corner_relation (hs : ∀ x y, P x y ≠ 0 ↔ (G □ H).Adj x y)
    {r : ℝ} (h2 : P^2 = r • (1 : Matrix (V × W) (V × W) ℝ))
    {a b : V} {u v : W} (hab : G.Adj a b) (huv : H.Adj u v) :
    P (a,u) (b,u) * P (b,u) (b,v) = -(P (a,u) (a,v) * P (a,v) (b,v)) := by
  have ab : (a,u) ≠ (b,v) := fun h => hab.ne (congrArg Prod.fst h)
  have ba : (b,u) ≠ (a,v) := fun h => hab.ne (congrArg Prod.fst h).symm
  have h := congrArg (fun A : Matrix (V × W) (V × W) ℝ => A (a,u) (b,v)) h2
  simp only [sq, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne ab, smul_zero] at h
  apply eq_neg_of_add_eq_zero_left
  rw [← sum_pair (f := fun z => P (a,u) z * P z (b,v)) ba]
  refine Eq.trans (sum_subset (subset_univ _) ?_) h
  intro z _ hz
  by_contra hne
  have hx := (hs _ _).mp (left_ne_zero_of_mul hne)
  have hy := (hs _ _).mp (right_ne_zero_of_mul hne)
  exact hz (by simpa only [mem_insert, mem_singleton, or_comm] using
    cross_common G H hab huv z hx hy)

def triangleProduct (a b c : V) (u : W) :=
  P (a,u) (b,u) * P (b,u) (c,u) * P (c,u) (a,u)

theorem triangle_flip (hs : ∀ x y, P x y ≠ 0 ↔ (G □ H).Adj x y)
    {r : ℝ} (h2 : P^2 = r • (1 : Matrix (V × W) (V × W) ℝ))
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    {u v : W} (huv : H.Adj u v) :
    triangleProduct P a b c u = -triangleProduct P a b c v := by
  have hn (x : V) : P (x,u) (x,v) ≠ 0 := (hs _ _).mpr (Or.inr ⟨huv, rfl⟩)
  have h1 := corner_relation G H P hs h2 hab huv
  have h2' := corner_relation G H P hs h2 hbc huv
  have h3 := corner_relation G H P hs h2 hca huv
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (hn a) (hn b)) (hn c))
  unfold triangleProduct
  calc
    _ = P (a,u) (b,u) * P (b,u) (b,v) *
        (P (b,u) (c,u) * P (c,u) (c,v)) * (P (c,u) (a,u) * P (a,u) (a,v)) := by ring
    _ = _ := by rw [h1, h2', h3]; ring

theorem no_triangle_product (hs : ∀ x y, P x y ≠ 0 ↔ (G □ H).Adj x y)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    {u v w : W} (huv : H.Adj u v) (hvw : H.Adj v w) (hwu : H.Adj w u)
    (r : ℝ) : P^2 ≠ r • (1 : Matrix (V × W) (V × W) ℝ) := by
  intro h2
  have f := fun {x y : W} (h : H.Adj x y) => triangle_flip G H P hs h2 hab hbc hca h
  have hn {i j : V} (h : G.Adj i j) : P (i,u) (j,u) ≠ 0 := (hs _ _).mpr (Or.inl ⟨h, rfl⟩)
  have h0 : triangleProduct P a b c u ≠ 0 := mul_ne_zero (mul_ne_zero (hn hab) (hn hbc)) (hn hca)
  exact h0 (by linarith only [f huv, f hvw, f hwu])

variable {n q : ℕ}

def peel (n q : ℕ) : (Fin q × Word n q) ≃ Word (n+1) q :=
  Fin.consEquiv (fun _ => Fin q)

theorem peel_adj (x y : Fin q × Word n q) :
    (hamming (n+1) q).Adj (peel n q x) (peel n q y) ↔
      ((⊤ : SimpleGraph (Fin q)) □ hamming n q).Adj x y := by
  obtain ⟨a, u⟩ := x
  obtain ⟨b, v⟩ := y
  simp only [SimpleGraph.boxProd_adj, SimpleGraph.top_adj, peel, Fin.consEquiv_apply]
  constructor
  · rintro ⟨i, hi, hu⟩
    cases i using Fin.cases with
    | zero =>
      left
      refine ⟨hi, ?_⟩
      funext j
      by_contra h
      exact Fin.succ_ne_zero j (hu j.succ h)
    | succ i =>
      right
      refine ⟨⟨i, hi, ?_⟩, ?_⟩
      · intro j hj
        exact Fin.succ_injective _ (hu j.succ hj)
      · by_contra h
        exact Fin.succ_ne_zero i (hu 0 h).symm
  · rintro (⟨ha, rfl⟩ | ⟨⟨i, hi, hu⟩, rfl⟩)
    · refine ⟨0, ha, ?_⟩
      intro j
      cases j using Fin.cases <;> simp
    · refine ⟨i.succ, hi, ?_⟩
      intro j
      cases j using Fin.cases with
      | zero => simp
      | succ j => exact fun h => congrArg Fin.succ (hu j h)

theorem hamming_obstruction (hq : 3 ≤ q)
    (A : Matrix (Word (n+2) q) (Word (n+2) q) ℝ)
    (hs : ∀ x y, A x y ≠ 0 ↔ (hamming (n+2) q).Adj x y)
    (r : ℝ) : A^2 ≠ r • (1 : Matrix (Word (n+2) q) (Word (n+2) q) ℝ) := by
  intro h
  let a : Fin q := ⟨0, by omega⟩
  let b : Fin q := ⟨1, by omega⟩
  let c : Fin q := ⟨2, by omega⟩
  let T : SimpleGraph (Fin q) := ⊤
  have hab : T.Adj a b := by simp [T,a,b]
  have hbc : T.Adj b c := by simp [T,b,c]
  have hca : T.Adj c a := by simp [T,c,a]
  let tag : Fin q → Word (n+1) q := fun i => peel n q (i, fun _ => a)
  have ht {i j : Fin q} (hij : T.Adj i j) : (hamming (n+1) q).Adj (tag i) (tag j) :=
    (peel_adj (i,fun _ => a) (j,fun _ => a)).mpr (Or.inl ⟨hij,rfl⟩)
  let e := peel (n+1) q
  have hs' (x y) : A.submatrix e e x y ≠ 0 ↔ (T □ hamming (n+1) q).Adj x y :=
    (hs _ _).trans (peel_adj _ _)
  apply no_triangle_product T (hamming (n+1) q) _ hs' hab hbc hca
    (ht hab) (ht hbc) (ht hca) r
  rw [sq, submatrix_mul_equiv, ← sq, h, submatrix_smul,
    Pi.smul_apply, Pi.smul_apply, submatrix_one _ e.injective]

end InterlacingAndEntropy.Spectral
