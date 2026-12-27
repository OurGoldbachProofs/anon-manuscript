import EffectiveCharacterSumsAndLinnik.PolyaVinogradovParity
import Mathlib.Data.Nat.PrimeFin

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveCharacterSumsAndLinnik

variable {f : ℕ}

noncomputable def masked (χ : DirichletCharacter ℂ f) (P : Finset ℕ) (m : ℕ) : ℂ :=
  if ∀ r ∈ P, ¬r ∣ m then χ m else 0

noncomputable def siftedPrefix (χ : DirichletCharacter ℂ f) (P : Finset ℕ) (N : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 N, masked χ P m

theorem mask_product (χ : DirichletCharacter ℂ f) {P : Finset ℕ}
    (hP : ∀ r ∈ P, Nat.Prime r) {p : ℕ} (hp : p.Prime) (h : p ∉ P) (m : ℕ) :
    masked χ P (m*p) = χ p * masked χ P m := by
  have e : (∀ r ∈ P, ¬r ∣ m*p) ↔ (∀ r ∈ P, ¬r ∣ m) := by
    constructor
    · exact fun t r hr hd => t r hr (dvd_mul_of_dvd_left hd p)
    · intro t r hr hd
      have u := ((hP r hr).dvd_mul.mp hd).resolve_left (t r hr)
      exact h (((Nat.dvd_prime hp).mp u).resolve_left (hP r hr).ne_one ▸ hr)
  unfold masked
  simp only [e, Nat.cast_mul, map_mul]
  split <;> ring

theorem sieve_step (χ : DirichletCharacter ℂ f) {P : Finset ℕ}
    (hP : ∀ r ∈ P, Nat.Prime r) {p : ℕ} (hp : p.Prime) (h : p ∉ P) (N : ℕ) :
    siftedPrefix χ (insert p P) N = siftedPrefix χ P N - χ p * siftedPrefix χ P (N/p) := by
  have e : χ p * siftedPrefix χ P (N/p) =
      ∑ m ∈ Finset.Icc 1 N with p ∣ m, masked χ P m := by
    rw [siftedPrefix, Finset.mul_sum]
    apply Finset.sum_bij' (fun m _ => m*p) (fun j _ => j/p)
    · intro m hm
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.mul_pos h1 hp.pos, (Nat.le_div_iff_mul_le hp.pos).mp h2⟩, dvd_mul_left _ _⟩
    · intro m hm
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hm
      obtain ⟨hu,hv⟩ := Finset.mem_Icc.mp h1
      exact Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hp.pos).mpr
        (by simpa using Nat.le_of_dvd hu h2), Nat.div_le_div_right hv⟩
    · exact fun m _ => Nat.mul_div_cancel m hp.pos
    · exact fun j hj => Nat.div_mul_cancel (Finset.mem_filter.mp hj).2
    · exact fun m _ => (mask_product χ hP hp h m).symm
  rw [e, Finset.sum_filter, siftedPrefix, siftedPrefix, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  by_cases u : p ∣ m <;> simp [masked, u]

theorem sifted_bound {χ : DirichletCharacter ℂ f} {B : ℝ}
    (hb : ∀ N, ‖prefixSum χ N‖ ≤ B) (P : Finset ℕ) (hP : ∀ r ∈ P, Nat.Prime r) (N : ℕ) :
    ‖siftedPrefix χ P N‖ ≤ 2^P.card*B := by
  induction P using Finset.induction_on generalizing N with
  | empty => simpa [siftedPrefix, masked, prefixSum] using hb N
  | @insert p P h ih =>
    have ht (r : ℕ) (hr : r ∈ P) := hP r (Finset.mem_insert_of_mem hr)
    rw [sieve_step χ ht (hP p (Finset.mem_insert_self _ _)) h, Finset.card_insert_of_notMem h,
      pow_succ]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    exact (add_le_add (ih ht N) ((mul_le_of_le_one_left (norm_nonneg _)
      (χ.norm_le_one _)).trans (ih ht (N/p)))).trans_eq (by ring)

theorem mask_coprime {d : ℕ} (hd : d ≠ 0) (m : ℕ) :
    (∀ r ∈ d.primeFactors, ¬r ∣ m) ↔ m.Coprime d := by
  constructor
  · intro h
    by_contra e
    obtain ⟨r,hr,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp e
    exact h r (Nat.mem_primeFactors.mpr ⟨hr,h2,hd⟩) h1
  · intro h r hr h1
    obtain ⟨hp,h2,_⟩ := Nat.mem_primeFactors.mp hr
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,hp,h1,h2⟩ h

theorem induced_prefix {q : ℕ} [NeZero q] (hf : f ∣ q)
    (χ : DirichletCharacter ℂ f) (N : ℕ) :
    prefixSum (DirichletCharacter.changeLevel hf χ) N = siftedPrefix χ (q/f).primeFactors N := by
  have hd : q/f ≠ 0 := fun e => NeZero.ne q (by simpa [e] using (Nat.mul_div_cancel' hf).symm)
  apply Finset.sum_congr rfl
  intro m _
  have e : m.Coprime q ↔ m.Coprime f ∧ m.Coprime (q/f) := by
    rw [← Nat.coprime_mul_iff_right, Nat.mul_div_cancel' hf]
  by_cases hu : IsUnit (m : ZMod q)
  · have he := χ.changeLevel_eq_cast_of_dvd hf hu.unit
    rw [hu.unit_spec, ← ZMod.castHom_apply (h := hf), map_natCast (ZMod.castHom hf (ZMod f))] at he
    have hc := (e.mp ((ZMod.isUnit_iff_coprime m q).mp hu)).2
    simp only [masked, mask_coprime hd]
    split
    · exact he
    · contradiction
  rw [MulChar.map_nonunit _ hu]
  rw [ZMod.isUnit_iff_coprime, e] at hu
  simp only [masked, mask_coprime hd]
  split
  · rename_i hc
    exact (χ.map_nonunit (mt (ZMod.isUnit_iff_coprime m f).mp (fun h => hu ⟨h,hc⟩))).symm
  · rfl

theorem imprimitive_bound {q : ℕ} [NeZero q] (hf : f ∣ q)
    {χ : DirichletCharacter ℂ f} {B : ℝ} (hb : ∀ N, ‖prefixSum χ N‖ ≤ B) (N : ℕ) :
    ‖prefixSum (DirichletCharacter.changeLevel hf χ) N‖ ≤ 2^(q/f).primeFactors.card*B := by
  rw [induced_prefix]
  exact sifted_bound hb _ (fun _ h => (Nat.mem_primeFactors.mp h).1) N

end EffectiveCharacterSumsAndLinnik
