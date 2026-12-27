import GaloisEmbeddingAndMassey.Interfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey
namespace Window
open Real Finset
noncomputable section

theorem member (N : ℕ) (C : ℕ → Prop) (X H q : ℕ) :
    q ∈ interval N C X H ↔ X < q ∧ q ≤ X+H ∧ q.Prime ∧ ¬ q ∣ N ∧ C q := by
  classical
  simp only [interval,primes,mem_sdiff,mem_filter,mem_range,Nat.lt_succ_iff]
  grind

variable {I : Type} [Fintype I]

/-- Sift by the nonzero vectors in a prospective quotient kernel.
The subsets can overlap, and each may use a different Galois extension. -/
theorem sift (S : Finset ℕ) (B : I → Finset ℕ) (w : ℕ → ℝ)
    (L X δ E P : ℝ) (p : P = (Fintype.card I : ℝ) + 1)
    (hx : 0 ≤ X) (hd : 0 ≤ δ) (hl : 0 < L) (he : 0 ≤ E)
    (small : 10 * P * E ≤ X) (wt : ∀ q ∈ S, w q ≤ L)
    (pos : ∀ q, 0 ≤ w q) (lo : δ * (X-2*E) ≤ ∑ q ∈ S, w q)
    (hi : ∀ i, P * (∑ q ∈ B i, w q) ≤ δ * (X+2*E)) :
    δ * X / (2 * P * L) ≤ ((S \ (univ.biUnion B)).card : ℝ) := by
  classical
  let G := S \ (univ.biUnion B)
  have hp : 0 < P := by rw [p]; positivity
  have split : ∑ q ∈ S, w q ≤ (∑ q ∈ G, w q) + ∑ i, ∑ q ∈ B i, w q := by
    calc
      _ ≤ ∑ q ∈ G ∪ (univ.biUnion B), w q := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro q hq
          by_cases h : q ∈ univ.biUnion B
          · exact mem_union_right _ h
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hq,h⟩)
        exact fun q _ _ => pos q
      _ ≤ _ := by
        rw [sum_union (show Disjoint G (univ.biUnion B) from sdiff_disjoint)]
        have aux (s : Finset I) : ∑ q ∈ s.biUnion B, w q ≤ ∑ i ∈ s, ∑ q ∈ B i, w q := by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert i s hi ih =>
            rw [biUnion_insert,sum_insert hi]
            have g : 0 ≤ ∑ q ∈ B i ∩ s.biUnion B, w q :=
              sum_nonneg (fun q _ => pos q)
            have eq : (∑ q ∈ B i ∪ s.biUnion B, w q) + (∑ q ∈ B i ∩ s.biUnion B, w q)
                = (∑ q ∈ B i, w q) + ∑ q ∈ s.biUnion B, w q := sum_union_inter
            linarith only [g,ih,eq]
        exact add_le_add_right (aux univ) _
  have a : ∑ q ∈ G, w q ≤ G.card * L := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum (fun q hq => wt q (mem_sdiff.mp hq).1)
  have b : P * (∑ i, ∑ q ∈ B i, w q) ≤ (P-1)*(δ*(X+2*E)) := by
    rw [mul_sum,show P-1 = (Fintype.card I:ℝ) by linarith,
      ← nsmul_eq_mul,← card_univ,← sum_const]
    exact sum_le_sum (fun i _ => hi i)
  have c := mul_le_mul_of_nonneg_left (lo.trans
    (split.trans (add_le_add_left a _))) hp.le
  apply (div_le_iff₀ (by positivity)).mpr
  change δ * X ≤ G.card * (2 * P * L)
  linarith only [c,b,mul_le_mul_of_nonneg_left small hd,
    mul_nonneg hd he,mul_nonneg hd hx]

theorem mass (N n X H : ℕ) (δ : ℝ) (C : ℕ → Prop)
    (h : Endpoints N n X H δ C) :
    |(∑ q ∈ interval N C X H, log (q:ℝ))/δ - (H:ℝ)| ≤
      2 * (100 * n * √(X:ℝ) * height N X ^ 2) := by
  classical
  have sub : primes N C X ⊆ primes N C (X+H) := by
    intro q
    simp only [primes,mem_filter,mem_range]
    exact fun z => ⟨by have := z.1; omega,z.2⟩
  have diff : ∑ q ∈ interval N C X H, log (q:ℝ) = theta N C (X+H) - theta N C X := by
    rw [interval,theta,theta,eq_sub_iff_add_eq, sum_sdiff sub]
  have e := abs_le.mp (h X (.inl rfl))
  have f := abs_le.mp (h (X+H) (.inr rfl))
  push_cast at f
  rw [diff,sub_div,abs_le]
  constructor <;> linarith only [e.1,e.2,f.1,f.2]

/-- Count the primes in a window of length H. -/
theorem lower (N n X H : ℕ) (δ : ℝ) (C : ℕ → Prop) (hx : 2 ≤ X) (hd : 0 < δ)
    (large : 400 * n * √(X:ℝ) * height N X ^ 2 ≤ (H:ℝ))
    (h : Endpoints N n X H δ C) :
    δ * H / (2 * log ((X:ℝ)+H)) ≤ (interval N C X H).card := by
  have xx : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hl : 0 < log ((X:ℝ)+H) := log_pos (by linarith [Nat.cast_nonneg (α := ℝ) H])
  have hm := (abs_le.mp (mass _ _ _ _ _ _ h)).1
  have lo : (H:ℝ)/2 ≤ (∑ q ∈ interval N C X H, log (q:ℝ))/δ := by
    linarith only [hm,large]
  have up : ∑ q ∈ interval N C X H, log (q:ℝ) ≤
      (interval N C X H).card * log ((X:ℝ)+H) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro q hq
    obtain ⟨_,hqx,hp,_⟩ := (member _ _ _ _ _).mp hq
    apply log_le_log (by exact_mod_cast hp.pos)
    exact_mod_cast hqx
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [(le_div_iff₀ hd).mp lo,up]

theorem after_tests (N n X H : ℕ) (C : ℕ → Prop) (T : I → ℕ → Prop) (δ P : ℝ)
    (hx : 2 ≤ X) (hd : 0 < δ) (p : P = (Fintype.card I:ℝ)+1)
    (large : 1000 * ((n:ℝ)*P) * √(X:ℝ) * height N X ^ 2 ≤ (H:ℝ))
    (start : Endpoints N n X H δ C)
    (test : ∀ i, interval N (T i) X H = ∅ ∨
      ∃ d, 0 < d ∧ P*d ≤ δ ∧ Endpoints N n X H d (T i)) :
    δ * H / (2 * P * log ((X:ℝ)+H)) ≤
      ((interval N C X H \ (univ.biUnion fun i => interval N (T i) X H)).card:ℝ) := by
  have xx : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hl : 0 < log ((X:ℝ)+H) := log_pos (by linarith [Nat.cast_nonneg (α := ℝ) H])
  have hp : 0 < P := by rw [p]; positivity
  let E := 100 * (n:ℝ) * √(X:ℝ) * height N X ^ 2
  have he : 0 ≤ E := by unfold E; positivity
  apply sift _ _ (fun q => log (q:ℝ)) _ H _ E _ p (by positivity) hd.le hl he
  · unfold E
    linarith only [large]
  · intro q hq
    obtain ⟨_,hqx,hq',_⟩ := (member _ _ _ _ _).mp hq
    apply log_le_log (by exact_mod_cast hq'.pos)
    exact_mod_cast hqx
  · intro q
    by_cases h : q = 0
    · simp [h]
    exact log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  · have u := (abs_le.mp (mass _ _ _ _ _ _ start)).1
    rw [mul_comm]
    apply (le_div_iff₀ hd).mp
    unfold E
    linarith
  · intro i
    rcases test i with h|⟨d,dpos,b,e⟩
    · rw [h,sum_empty,mul_zero]; positivity
    have u := (abs_le.mp (mass _ _ _ _ _ _ e)).2
    have a : ∑ q ∈ interval N (T i) X H, log (q:ℝ) ≤ (H+2*E)*d := by
      apply (div_le_iff₀ dpos).mp
      unfold E
      linarith
    apply (mul_le_mul_of_nonneg_left a hp.le).trans
    rw [mul_comm _ d,← mul_assoc]
    exact mul_le_mul_of_nonneg_right b (by positivity)

variable {F U V : Type} [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V]

/-- Prescribe a single row on the quotient by the desired kernel. -/
theorem row {u : U} (hu : u ≠ 0) (g : U →ₗ[F] F) :
    ∃ S : U →ₗ[F] U →ₗ[F] F, (∀ x y, S x y = S y x) ∧ S u = g := by
  obtain ⟨f,h⟩ := Module.Projective.exists_dual_eq_one F hu
  refine ⟨f.smulRight g + g.smulRight f - (g u) • f.smulRight f,?_,?_⟩
  · intro x y
    simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.smulRight_apply,smul_eq_mul]
    ring
  · simp [LinearMap.smulRight_apply,h]

/-- Given the prescribed zero rows, count primes where the induced map
on the quotient is injective. Only one extra row is tested at a time. -/
theorem injective_count [Fintype U] (N n X H : ℕ) (C : ℕ → Prop)
    (A : ℕ → U →ₗ[F] V) (δ : ℝ) (hx : 2 ≤ X) (hd : 0 < δ)
    (large : 1000 * ((n:ℝ)*Fintype.card U) * √(X:ℝ) * height N X ^ 2 ≤ (H:ℝ))
    (start : Endpoints N n X H δ C)
    (test : ∀ u : U, u ≠ 0 →
      interval N (fun q => C q ∧ A q u = 0) X H = ∅ ∨
      ∃ d, 0 < d ∧ Fintype.card U*d ≤ δ ∧
        Endpoints N n X H d (fun q => C q ∧ A q u = 0)) :
    δ * H / (2 * Fintype.card U * log ((X:ℝ)+H)) ≤
      ((interval N (fun q => C q ∧ Function.Injective (A q)) X H).card:ℝ) := by
  classical
  let T := fun (i : {u : U // u ≠ 0}) (q : ℕ) => C q ∧ A q i = 0
  have p : (Fintype.card U:ℝ) = (Fintype.card {u : U // u ≠ 0}:ℝ)+1 := by
    have f : Fintype.card {u : U // u ≠ 0} = Fintype.card U - 1 := by
      simp
    have hn := Fintype.card_pos (α := U)
    exact_mod_cast (show Fintype.card U = Fintype.card {u : U // u ≠ 0}+1 by omega)
  apply (after_tests N n X H C T δ _ hx hd p large start
    (fun i => test i i.property)).trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro q hq
  obtain ⟨a,b⟩ := mem_sdiff.mp hq
  obtain ⟨l,r,pr,ex,c⟩ := (member _ _ _ _ _).mp a
  refine (member _ _ _ _ _).mpr ⟨l,r,pr,ex,c,LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr ?_)⟩
  intro u h
  by_contra ne
  exact b (mem_biUnion.mpr ⟨⟨u,ne⟩,mem_univ _,(member _ _ _ _ _).mpr
    ⟨l,r,pr,ex,c,h⟩⟩)

end
end Window

end GaloisEmbeddingAndMassey
