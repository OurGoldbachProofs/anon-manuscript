module
public import CubicTwistsAndSumOfTwoCubes.CtcPrimary

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

def block (t r : ℕ) : Form (Space t r) where
  toFun x :=
    { toFun := fun y => x.1 ⬝ᵥ y.2.1 - x.2.1 ⬝ᵥ y.1
      map_zero' := by simp
      map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]; abel }
  map_zero' := by ext; simp
  map_add' := by
    intro x y
    ext z
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply, Prod.fst_add,
      Prod.snd_add, add_dotProduct]
    abel

lemma block_formula {t r : ℕ} (x y : Space t r) :
    block t r x y = x.1 ⬝ᵥ y.2.1 - x.2.1 ⬝ᵥ y.1 := rfl

lemma block_alternating {t r : ℕ} (x : Space t r) : block t r x x = 0 := by
  rw [block_formula, dotProduct_comm, sub_self]

lemma block_radical {t r : ℕ} (x : Space t r) :
    x ∈ (block t r).ker ↔ x.1 = 0 ∧ x.2.1 = 0 := by
  rw [AddMonoidHom.mem_ker]
  refine ⟨fun h => ⟨?_,?_⟩, ?_⟩
  · funext i
    simpa [block_formula] using DFunLike.congr_fun h (0, Pi.single i 1, 0)
  · funext i
    simpa [block_formula] using DFunLike.congr_fun h (Pi.single i 1, 0, 0)
  · intro h
    ext
    simp [block_formula,h.1,h.2]

def radicalEquiv (t r : ℕ) : ↥(block t r).ker ≃ Vector3 r where
  toFun x := x.val.2.2
  invFun z := ⟨(0,0,z),(block_radical _).mpr ⟨rfl,rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    have h := (block_radical _).mp x.property
    exact Prod.ext h.1.symm (Prod.ext h.2.symm rfl)
  right_inv _ := rfl

lemma vector_card (d : ℕ) : Nat.card (Vector3 d) = 3^d := by
  rw [Vector3, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

lemma space_card (t r : ℕ) : Nat.card (Space t r) = 3^(2*t+r) := by
  rw [Space, Nat.card_prod, Nat.card_prod, vector_card, vector_card, two_mul, pow_add,
    pow_add, mul_assoc]

lemma radical_card (t r : ℕ) : Nat.card (block t r).ker = 3^r := by
  rw [Nat.card_congr (radicalEquiv t r), vector_card]

theorem growth_three : Nat.card (Space 1 1) = 27 ∧ Nat.card (block 1 1).ker = 3 ∧
    Nat.card (block 1 1).range = 9 ∧ ∀ x : Space 1 1, block 1 1 x x = 0 := by
  have e := (block 1 1).ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (block 1 1)).toEquiv,
    radical_card, space_card] at e
  exact ⟨space_card _ _, radical_card _ _, by change 27 = Nat.card (block 1 1).range * 3 at e; omega, block_alternating⟩

theorem same_dimension_different_radical_3 :
    ∃ B C : Form (Space 1 0), (∀ x, B x x = 0 ∧ C x x = 0) ∧
      Nat.card B.ker = 1 ∧ Nat.card C.ker = 9 := by
  refine ⟨block 1 0,0,fun x => ⟨block_alternating x,rfl⟩,radical_card _ _,?_⟩
  rw [AddMonoidHom.ker_zero, AddSubgroup.card_top, space_card]
  decide

theorem fixed_size_barrier_3 {V : Type} [AddCommGroup V] {k t r : ℕ}
    (h : Nat.card V = 3^(2*t+r)) (bound : 3 * Nat.card V ≤ 3^k) :
    2*t+r+1 ≤ k := by
  rw [h, mul_comm, ← pow_succ] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp bound

theorem block_conclusion {A : Type} [AddCommGroup A] [Finite A] {t r R : ℕ}
    (D : DescentData3 (Space t r) A R) (h : D.ct = block t r)
    (hr : r ≤ 1) (par : (-1 : ℤ)^R = (-1 : ℤ)^r) :
    R = r ∧ D.kummer.ker = D.ct.ker ∧
    Nonempty (↥(AddCommGroup.primaryComponent A 3) ≃+ Vector3 (2*t)) := by
  have hc : Nat.card D.ct.ker = 3^r := by rw [h, radical_card]
  have hb := rank_bound D hc
  have eq : R = r := by
    by_contra he
    rw [show R = 0 by omega, show r = 1 by omega] at par
    norm_num at par
  subst R
  have hk := AddSubgroup.eq_of_le_of_card_ge (radical_lower D) (by rw [hc,D.size])
  exact ⟨rfl, hk, primary_model D hk (space_card _ _)⟩

end CubicTwistsAndSumOfTwoCubes
