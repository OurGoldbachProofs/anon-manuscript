import CondensedDeepExt.CrtResidues

/-! Finite Chinese remaindering on locally constant sections. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
open LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
namespace CondensedDeepExt.Crt
local notation "Fr" => LiquidNullSequence.Free
variable {T U : LightProfinite.{0}}

lemma crt_apply {m : ℕ} (hm : m ≠ 0) (x : ZMod m) (q : m.primeFactors) :
    ZMod.equivPi m hm x q = red (m.ordProj_dvd q.val) x := by
  let ev := Pi.evalRingHom (fun p : m.primeFactors => ZMod (p.val ^ m.factorization p.val)) q
  exact DFunLike.congr_fun (Subsingleton.elim
    (ev.comp (ZMod.equivPi m hm).toRingHom) (red (m.ordProj_dvd q.val))) x

lemma crt_ext {m : ℕ} (hm : m ≠ 0) {x y : ZMod m}
    (h : ∀ (p : Nat.Primes) (i : ℕ) (hp : p.val ^ i ∣ m), red hp x = red hp y) : x = y := by
  apply (ZMod.equivPi m hm).injective
  funext q
  rw [crt_apply, crt_apply]
  exact h ⟨q.val, Nat.prime_of_mem_primeFactors q.2⟩ (m.factorization q.val) _

abbrev Pieces (T : LightProfinite.{0}) := ∀ p : Nat.Primes, Fr T ⟶ Adic p.val

def primeOfFactor {m : ℕ} (q : m.primeFactors) : Nat.Primes :=
  ⟨q.val, Nat.prime_of_mem_primeFactors q.2⟩

def parts (f : Pieces T) (m : ℕ) (q : m.primeFactors) :
    LocallyConstant T (ZMod (q.val ^ m.factorization q.val)) :=
  localDigit (primeOfFactor q) (f _) (m.factorization q.val)

def glue (f : Pieces T) (m : ℕ) (hm : m ≠ 0) : LocallyConstant T (ZMod m) := by
  let v := fun t : T => (ZMod.equivPi m hm).symm (fun q => parts f m q t)
  refine ⟨v, (IsLocallyConstant.iff_eventually_eq _).mpr (fun t => ?_)⟩
  have e := Filter.eventually_all.mpr
    (fun q : m.primeFactors => (parts f m q).isLocallyConstant.eventually_eq t)
  exact e.mono fun _ h => congrArg (ZMod.equivPi m hm).symm (funext h)

lemma glue_exact (f : Pieces T) (m : ℕ) (hm : m ≠ 0) (q : m.primeFactors) (t : T) :
    red (m.ordProj_dvd q.val) (glue f m hm t) = parts f m q t := by
  rw [← crt_apply hm]
  exact congrFun ((ZMod.equivPi m hm).apply_symm_apply (fun r => parts f m r t)) q

lemma glue_red (f : Pieces T) (m : ℕ) (hm : m ≠ 0)
    (p : Nat.Primes) (i : ℕ) (h : p.val ^ i ∣ m) (t : T) :
    red h (glue f m hm t) = localDigit p (f p) i t := by
  by_cases hi : i = 0
  · have hs : Subsingleton (ZMod (p.val ^ i)) := ZMod.subsingleton_iff.mpr (by rw [hi, pow_zero])
    exact hs.elim _ _
  have hp : p.val ∈ m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨p.2, (dvd_pow_self p.val hi).trans h, hm⟩
  let q : m.primeFactors := ⟨p.val, hp⟩
  have hk := (p.2.pow_dvd_iff_le_factorization hm).mp h
  rw [← red_comp (Nat.pow_dvd_pow p.val hk) (m.ordProj_dvd p.val)]
  rw [show red (m.ordProj_dvd p.val) (glue f m hm t) = parts f m q t from
    glue_exact f m hm q t]
  exact localDigit_red p (f p) hk t

lemma glue_compatible (f : Pieces T) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : m ∣ n) (t : T) : red h (glue f n hn t) = glue f m hm t := by
  apply crt_ext hm
  intro p i hp
  rw [red_comp, glue_red f n hn p i, glue_red f m hm p i]

def gluedFamily (f : Pieces T) : Family factorialBase T :=
  fun i => glue f (place factorialBase i) (place_pos factorial_lower i).ne'

lemma glued_compatible (f : Pieces T) : Compatible (gluedFamily f) :=
  fun i t => glue_compatible f _ _ (place_chain factorialBase i) t

lemma glued_global (f : Pieces T) {g : Fr T ⟶ ProfiniteIntegers}
    (hg : residues g = gluedFamily f) (p : Nat.Primes) (i : ℕ) (t : T) :
    global g (pow_pos p.2.pos i) t = localDigit p (f p) i t := by
  rw [global_at g _ (factorial_multiple (pow_pos p.2.pos i)), hg]
  exact glue_red f _ _ p i _ t

lemma global_injective {f g : Fr T ⟶ ProfiniteIntegers}
    (h : ∀ (p : Nat.Primes) (i : ℕ) (t : T),
      global f (pow_pos p.2.pos i) t = global g (pow_pos p.2.pos i) t) : f = g := by
  apply section_ext factorial_lower
  intro k t
  apply crt_ext (place_pos factorial_lower k).ne'
  intro p i hp
  rw [← global_at f (pow_pos p.2.pos i) hp, ← global_at g (pow_pos p.2.pos i) hp]
  exact h p i t

end CondensedDeepExt.Crt
