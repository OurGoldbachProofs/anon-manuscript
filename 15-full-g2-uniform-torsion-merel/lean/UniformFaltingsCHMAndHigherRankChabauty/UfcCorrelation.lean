import UniformFaltingsCHMAndHigherRankChabauty.UfcInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ufc

open MvPolynomial

theorem gridBound {K : Type} [Field K] {m : ℕ} {p : MvPolynomial (Fin m) K}
    (hp : p ≠ 0) (S : Finset K) (hz : ∀ f : Fin m → K, (∀ i, f i ∈ S) → eval f p = 0) :
    S.card ≤ p.totalDegree := by
  classical
  by_cases h : S.card = 0
  · simp [h]
  have hpos : (0 : ℚ≥0) < S.card := by exact_mod_cast Nat.pos_of_ne_zero h
  have hsz := schwartz_zippel_totalDegree hp S
  have hf : (Fintype.piFinset (fun _ : Fin m => S)).filter
      (fun f => eval f p = 0) = Fintype.piFinset (fun _ : Fin m => S) :=
    Finset.filter_true_of_mem (fun f hf => hz f (Fintype.mem_piFinset.mp hf))
  rw [hf,Fintype.card_piFinset] at hsz
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Nat.cast_pow,
    div_self (pow_ne_zero _ hpos.ne'),le_div_iff₀ hpos,one_mul] at hsz
  exact_mod_cast hsz

theorem correlatedFiber {C : Curve} {m e : ℕ} (f : Projection C e)
    {p : MvPolynomial (Fin m) C.K} (hp : p ≠ 0)
    (hz : ∀ t : Fin m → C.Point, eval (fun i => f.coord (t i)) p = 0) :
    AtMost C (e * p.totalDegree) := by
  classical
  intro s
  apply (Finset.card_le_mul_card_image (f := f.coord) s e
    (fun x _ => f.fibers _ x (fun _ h => (Finset.mem_filter.mp h).2))).trans
  apply Nat.mul_le_mul_left
  apply gridBound hp
  intro x hx
  have hu : ∀ i, ∃ Q : C.Point, f.coord Q = x i := by
    intro i
    obtain ⟨Q,_,hQ⟩ := Finset.mem_image.mp (hx i)
    exact ⟨Q,hQ⟩
  choose t ht using hu
  rw [show x = fun i => f.coord (t i) from (funext ht).symm]
  exact hz t

theorem atMostMono {C : Curve} {a b : ℕ} (h : AtMost C a) (hab : a ≤ b) : AtMost C b :=
  fun s => (h s).trans hab

theorem honestCard {C : Curve} {b : ℕ} (h : AtMost C b) :
    Finite C.Point ∧ Nat.card C.Point ≤ b := by
  have hf : Finite C.Point := by
    by_contra! hn
    have hi : (Set.univ : Set C.Point).Infinite := Set.infinite_univ
    obtain ⟨t,_,ht⟩ := hi.exists_subset_card_eq (b+1)
    exact (Nat.not_succ_le_self b) (by simpa [ht] using h t)
  let _ := Fintype.ofFinite C.Point
  exact ⟨hf,by simpa [Nat.card_eq_fintype_card] using h Finset.univ⟩

theorem powerInduction {G : Target → Prop} (lang : StrongBombieriLang G)
    {n : ℕ} {S : Set Curve} (plan : PowerPlan G n S) :
    ∃ b : ℕ, ∀ C ∈ S, AtMost C b := by
  induction n generalizing S with
  | zero =>
    rw [PowerPlan] at plan
    exact ⟨0,by simp [plan]⟩
  | succ n ih =>
    rw [PowerPlan] at plan
    obtain ⟨T,m,F,hT,_,hF⟩ := plan
    obtain ⟨Z,hz,hproper,hex⟩ := lang T hT
    obtain ⟨R,e,D,_,hR,hcorr⟩ := hF Z hz hproper _ (hex ℚ)
    obtain ⟨a,ha⟩ := ih hR
    refine ⟨max a (e*D),?_⟩
    intro C hc
    by_cases h : C ∈ R
    · exact atMostMono (ha C h) (le_max_left _ _)
    obtain ⟨f,p,hp,hd,hpull⟩ := hcorr C hc h
    have hall : ∀ t : Fin m → C.Point, eval (fun i => f.coord (t i)) p = 0 :=
      fun t => hpull t (fun Q _ => Classical.em (T.Inside Z Q))
    exact atMostMono (correlatedFiber f hp hall)
      ((Nat.mul_le_mul_left e hd).trans (le_max_right _ _))

def envelope (b : ℕ → ℕ → ℕ) (g d : ℕ) :=
  (Finset.range (g+1)).sup (fun i => (Finset.range (d+1)).sup (b i))

theorem envelopeMono (b : ℕ → ℕ → ℕ) {g g' d d' : ℕ} (hg : g ≤ g') (hd : d ≤ d') :
    envelope b g d ≤ envelope b g' d' := by
  unfold envelope
  apply Finset.sup_le
  intro i hi
  exact (Finset.sup_mono (f := b i) (Finset.range_mono (Nat.succ_le_succ hd))).trans
    (Finset.le_sup (f := fun j => (Finset.range (d'+1)).sup (b j))
      (Finset.range_mono (Nat.succ_le_succ hg) hi))

theorem uniform {G : Target → Prop} {genus : Curve → ℕ} (lang : StrongBombieriLang G)
    (corr : Correlation genus G) :
    ∃ B : ℕ → ℕ → ℕ, (∀ g g' d d', g ≤ g' → d ≤ d' → B g d ≤ B g' d') ∧
      ∀ C, 2 ≤ genus C → 1 ≤ C.degree →
        Finite C.Point ∧ Nat.card C.Point ≤ B (genus C) C.degree := by
  have hu : ∀ g d, ∃ b, 2 ≤ g → 1 ≤ d → ∀ C ∈ stratum genus g d, AtMost C b := by
    intro g d
    by_cases h : 2 ≤ g ∧ 1 ≤ d
    · obtain ⟨n,plan⟩ := corr g d h.1 h.2
      obtain ⟨b,hb⟩ := powerInduction lang plan
      exact ⟨b,fun _ _ => hb⟩
    exact ⟨0,fun hg hd => (h ⟨hg,hd⟩).elim⟩
  choose b hb using hu
  refine ⟨envelope b,fun _ _ _ _ => envelopeMono b,?_⟩
  intro C hg hd
  apply honestCard
  apply atMostMono (hb (genus C) C.degree hg hd C ⟨rfl,rfl⟩)
  exact (Finset.le_sup (f := b (genus C)) (Finset.self_mem_range_succ C.degree)).trans
    (Finset.le_sup (f := fun i => (Finset.range (C.degree+1)).sup (b i))
      (Finset.self_mem_range_succ (genus C)))

end Ufc
