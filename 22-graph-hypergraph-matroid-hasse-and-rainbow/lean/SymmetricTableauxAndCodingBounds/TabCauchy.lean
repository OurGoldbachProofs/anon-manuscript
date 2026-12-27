module
public import SymmetricTableauxAndCodingBounds.TabFinite

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Tableau

open Finset

variable {m n d D : ℕ}

def mass (B : Fin m → Fin n → ℕ) : ℕ := ∑ i, ∑ j, B i j

theorem insert_size (B : Fin m → Fin n → ℕ) : size (insert B).1 = mass B := by
  rw [← (insert B).2.2.content_sum]
  simp only [mass, content_Q]

theorem delete_mass (u : Pair m n) : mass (delete u) = size u.1 := by
  rw [← insert_size, insert_delete]

abbrev Fiber (m n d : ℕ) := Σ b : Diagram d, SSYT b.val n × SSYT b.val m

def widen (u : Fiber m n d) : Pair m n := ⟨u.1.val, u.2⟩

lemma widen_inj (m n d : ℕ) : Function.Injective (@widen m n d) := by
  rintro ⟨⟨a,ha⟩,p⟩ ⟨⟨b,hb⟩,q⟩ h
  simp only [widen, Sigma.mk.injEq] at h
  obtain ⟨rfl,h⟩ := h
  obtain rfl := eq_of_heq h
  rfl

lemma mass_bound (B : Fin m → Fin n → ℕ) (i : Fin m) (j : Fin n) :
    B i j ≤ mass B := by
  exact (single_le_sum (f := B i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
    (single_le_sum (f := fun x => ∑ y, B x y) (fun _ _ => Nat.zero_le _) (mem_univ i))

def pack (hd : d ≤ D) (u : Fiber m n d) (i : Fin m) (j : Fin n) : Fin (D+1) :=
  ⟨delete (widen u) i j, Nat.lt_succ_of_le <| (mass_bound _ i j).trans
    ((delete_mass (widen u)).le.trans (u.1.property.2.le.trans hd))⟩

def unpack (B : Fin m → Fin n → Fin (D+1)) (i : Fin m) (j : Fin n) : ℕ := B i j

lemma unpack_pack (hd : d ≤ D) (u : Fiber m n d) :
    unpack (pack hd u) = delete (widen u) := rfl

lemma pack_inj (m n : ℕ) (hd : d ≤ D) : Function.Injective (@pack m n d D hd) := by
  intro u v h
  have he := congrArg unpack h
  rw [unpack_pack, unpack_pack] at he
  apply widen_inj
  simpa only [insert_delete] using congrArg insert he

lemma pack_range (hd : d ≤ D) (B : Fin m → Fin n → Fin (D+1))
    (h : d = mass (unpack B)) : B ∈ Set.range (@pack m n d D hd) := by
  let p := insert (unpack B)
  let b : Diagram d := ⟨p.1, p.2.1.valid_shape, (insert_size _).trans h.symm⟩
  let u : Fiber m n d := ⟨b,p.2⟩
  refine ⟨u, ?_⟩
  have hu : unpack (pack hd u) = unpack B := delete_insert _
  funext i j
  exact Fin.ext (congrFun (congrFun hu i) j)

variable {R : Type*} [CommSemiring R] (x : Fin m → R) (y : Fin n → R)

noncomputable def weight {a : Shape} (T : SSYT a m) (z : Fin m → R) : R :=
  ∏ i, z i ^ T.content i

noncomputable def schur (a : Shape) (z : Fin m → R) : R :=
  ∑ T : SSYT a m, weight T z

def monomialWeight (B : Fin m → Fin n → ℕ) : R :=
  ∏ i, ∏ j, (x i * y j) ^ B i j

theorem insert_weight (B : Fin m → Fin n → ℕ) :
    monomialWeight x y B = weight (insert B).2.2 x * weight (insert B).2.1 y := by
  simp only [monomialWeight, mul_pow, weight, content_Q, content_P,
    prod_mul_distrib, prod_pow_eq_pow_sum]
  congr 1
  rw [prod_comm]
  simp only [prod_pow_eq_pow_sum]

theorem fiber_sum (d : ℕ) :
    ∑ u : Fiber m n d, weight u.2.2 x * weight u.2.1 y =
    ∑ b : Diagram d, schur b.val x * schur b.val y := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro b _
  rw [Fintype.sum_prod_type, schur, schur, mul_sum]
  simp only [sum_mul]

theorem cauchy_monomials (hd : d ≤ D) :
    (∑ B : Fin m → Fin n → Fin (D+1),
      if d = mass (unpack B) then monomialWeight x y (unpack B) else 0) =
    ∑ b : Diagram d, schur b.val x * schur b.val y := by
  rw [← fiber_sum]
  symm
  apply Fintype.sum_of_injective _ (pack_inj m n hd)
  · intro B hB
    exact ite_eq_right (fun he => hB (pack_range hd B he))
  · intro u
    rw [unpack_pack, delete_mass, ite_eq_left (show d = size (widen u).1 from u.1.property.2.symm),
      insert_weight, insert_delete]
    rfl

open Polynomial

/-- Truncate each geometric series after degree D before multiplying. -/
noncomputable def geometricProduct (D : ℕ) : Polynomial R :=
  ∏ i, ∏ j, ∑ k : Fin (D+1), (C (x i * y j) * X) ^ k.val

theorem geometric_expand (D : ℕ) : geometricProduct x y D =
    ∑ B : Fin m → Fin n → Fin (D+1),
      C (monomialWeight x y (unpack B)) * X ^ mass (unpack B) := by
  unfold geometricProduct
  simp only [Fintype.prod_sum]
  apply sum_congr rfl
  intro B _
  simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, ← map_pow, ← map_prod,
    monomialWeight, mass, unpack]

/-- Cauchy identity in every bidegree (d,d). Increasing the truncation
order D above d leaves this coefficient unchanged. -/
theorem cauchy (hd : d ≤ D) :
    (geometricProduct x y D).coeff d =
      ∑ b : Diagram d, schur b.val x * schur b.val y := by
  rw [geometric_expand, ← cauchy_monomials x y hd]
  change lcoeff R d _ = _
  rw [map_sum]
  apply sum_congr rfl
  intro B _
  exact coeff_C_mul_X_pow _ _ _

end SymmetricTableauxAndCodingBounds.Tableau
