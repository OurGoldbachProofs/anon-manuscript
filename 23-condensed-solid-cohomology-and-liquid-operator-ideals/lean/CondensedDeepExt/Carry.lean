import CondensedDeepExt.CarryDifference

noncomputable section
open CategoryTheory LiquidNullSequence CondensedDeep

namespace CondensedDeepExt.Carry

local notation "Fr" => LiquidNullSequence.Free

variable {T : LightProfinite.{0}} {w v : ℕ → ℕ}

lemma interval_factorial (i k : ℕ) : interval factorialBase i k = (i+2).ascFactorial k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [interval,ih,factorialBase,Nat.ascFactorial_succ]
    exact Nat.succ_ascFactorial (i+2) k

lemma interval_fixed (p i k : ℕ) : interval (fun _ => p) i k = p^k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [interval,ih,pow_succ']

/-- Factorial-localization difference equation with arbitrary complete radix target. -/
theorem factorial_general (T : LightProfinite.{0}) (hw : ∀ i, 2 ≤ w i) :
    Function.Bijective (fun a : ℕ → (Fr T ⟶ Completion w) =>
      fun i => a i - factorialBase i • a (i+1)) := by
  apply section_difference T hw
  intro n
  refine ⟨place w n,fun i => ?_⟩
  rw [interval_factorial]
  exact dvd_trans (Nat.dvd_factorial (place_pos hw n) le_rfl) (Nat.factorial_dvd_ascFactorial _ _)

theorem factorial_difference (T : LightProfinite.{0}) :
    Function.Bijective (fun a : ℕ → (Fr T ⟶ ProfiniteIntegers) =>
      fun i => a i - factorialBase i • a (i+1)) :=
  factorial_general T factorial_lower

theorem adic_difference (T : LightProfinite.{0}) (p : ℕ) (hp : 2 ≤ p) :
    Function.Bijective (fun a : ℕ → (Fr T ⟶ Adic p) =>
      fun i => a i - p • a (i+1)) := by
  apply section_difference (w := fun _ => p) (v := fun _ => p) T (fun _ => hp)
  exact fun n => ⟨n,fun i => by rw [interval_fixed,place_power]⟩

theorem cross_smul (T : LightProfinite.{0}) (p q : ℕ) (hq : 2 ≤ q) (h : Nat.Coprime p q) :
    Function.Bijective (fun x : Fr T ⟶ Adic q => p • x) := by
  have hw : ∀ i, 2 ≤ fixedBase q i := fun _ => hq
  constructor
  · intro x y e
    apply reduce_ext hw
    intro i
    apply LocallyConstant.ext
    intro t
    apply (bijective_coprime h i).injective
    change p • residues x i t = p • residues y i t
    rw [← LocallyConstant.smul_apply,← LocallyConstant.smul_apply,← reduce_smul,← reduce_smul]
    exact congrArg (fun a => residues a i t) e
  · intro y
    let d (i : ℕ) := Equiv.ofBijective _ (bijective_coprime h i)
    let a : Family (fixedBase q) T := fun i => (residues y i).map (d i).symm
    have ha (i : ℕ) (t : T) : p • a i t = residues y i t := (d i).apply_symm_apply _
    have hc : Compatible a := by
      intro i t
      apply (bijective_coprime h i).injective
      change p • transition (fixedBase q) i (a (i+1) t) = p • a i t
      rw [← map_nsmul,ha,ha]
      exact residues_compatible y i t
    obtain ⟨x,hx⟩ := residues_surjective hw hc
    refine ⟨x,reduce_ext hw ?_⟩
    intro i
    apply LocallyConstant.ext
    intro t
    dsimp only
    rw [reduce_smul,hx,LocallyConstant.smul_apply,ha]

theorem triangular {A : Type*} [AddCommGroup A] {p : ℕ}
    (h : Function.Bijective (fun x : A => p • x)) :
    Function.Bijective (fun a : ℕ → A =>
      fun i => (if i = 0 then 0 else a (i-1)) - p • a i) := by
  let e := Equiv.ofBijective _ h
  constructor
  · intro x y he
    funext i
    induction i with
    | zero =>
      apply h.injective
      simpa using congrFun he 0
    | succ i ih =>
      apply h.injective
      simpa [ih] using congrFun he (i+1)
  · intro b
    let a : ℕ → A := Nat.rec (e.symm (0-b 0)) (fun n x => e.symm (x-b (n+1)))
    have he (x : A) : p • e.symm x = x := e.apply_symm_apply x
    refine ⟨a,?_⟩
    funext i
    cases i with
    | zero =>
      change 0 - p • e.symm (0-b 0) = _
      rw [he,sub_sub_cancel]
    | succ i =>
      change (if i+1 = 0 then 0 else a (i+1-1)) - p • e.symm (a i-b (i+1)) = _
      rw [ite_eq_right (Nat.succ_ne_zero i),Nat.add_sub_cancel,he,sub_sub_cancel]

theorem cross_carry (T : LightProfinite.{0}) (p q : ℕ) (hq : 2 ≤ q) (h : Nat.Coprime p q) :
    Function.Bijective (fun a : ℕ → (Fr T ⟶ Adic q) =>
      fun i => (if i = 0 then 0 else a (i-1)) - p • a i) :=
  triangular (cross_smul T p q hq h)

end CondensedDeepExt.Carry
