import AlgebraicLifting.MixedVolume.Kronecker

/-! # The common annihilator in the graded quotient

The argument works even over finite fields. Split by any vertex with
nonzero image. Its kernel either vanishes, or gives a second strictly
larger family of relations for Noetherian induction. -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open MvPolynomial
variable {ι K : Type} [Field K] [Fintype ι] {P : ι → Poly ι}
  {B : Set (ι → ℝ)} {J : Family ι K}

def HighAnnihilator (P : ι → Poly ι) (B : Set (ι → ℝ)) (J : Family ι K) (i : ι) : Prop :=
  ∃ N : ℕ, ∀ n : ι →₀ ℕ, N ≤ n i → ∀ p ∈ space K P B n,
    (∀ v ∈ (P i).verts, atom K v * p ∈ J (n + step i)) → p ∈ J n

theorem common_annihilator (hc : IsCompact B) (hb : B ⊆ Set.Ici 0)
    (hj : Stable P J) (hle : J ≤ space K P B) (i : ι) : HighAnnihilator P B J i := by
  classical
  let W := space K P B
  have hw := stable_space K P B
  refine graded_induction hc hb (C := fun L => HighAnnihilator P B L i) ?_ hj hle
  intro L hL le ih
  by_cases hz : ∀ v ∈ (P i).verts, ∀ n, ∀ p ∈ W n, atom K v * p ∈ L (n + step i)
  · exact ⟨(P i).verts.card + 1,fun n hn _ hp _ => vanish_high hb hz n hn hp⟩
  push Not at hz
  obtain ⟨v,hv,n,p,hp,hn⟩ := hz
  let u := atom K v
  have hu : u ∈ slice K (P i).body := atom_mem _ (hull_mem hv)
  by_cases hf : FilterRegular W L i u
  · obtain ⟨N,hN⟩ := hf
    exact ⟨N,fun m hm q hq h => hN m hm q hq (h v hv)⟩
  have lt : L < addRow W L i u :=
    lt_of_le_not_ge (le_addRow _ _ _ _) fun eq => hn (eq _ (mul_mem_addRow hp))
  obtain ⟨A,hA⟩ := ih _ (hw.extend hL _ _) (hw.addRow_le le hu) lt
  obtain ⟨C,hC⟩ := ih _ (hw.colon hL _ _) (fun _ _ h => h.1) (strict_colon hL le hu hf)
  refine ⟨max A C + 1,fun m hm => ?_⟩
  have ha := hA m (by omega)
  have hk := hC (m - step i) (by rw [Finsupp.tsub_apply,step,Finsupp.single_eq_same]; omega)
  rw [← pred_step (show 0 < m i by omega)] at ha ⊢
  intro z hz h
  obtain ⟨q,hq,r,hr,rfl⟩ := mem_addRow_step.mp
    (ha z hz (fun w hw' => le_addRow _ _ _ _ _ (h w hw')))
  refine (L _).add_mem hq (mem_colon.mp (hk r hr ?_)).2
  intro w hw'
  have hs : atom K w ∈ slice K (P i).body := atom_mem _ (hull_mem hw')
  refine mem_colon.mpr ⟨hw i _ hs _ _ hr,?_⟩
  have e := h w hw'
  rw [mul_add,mul_left_comm (atom K w) u] at e
  exact ((L _).add_mem_iff_right (hL i _ hs _ _ hq)).mp e

def rowAction (P : Poly ι) (f : MvPolynomial ι K) (a : Option P.verts) :=
  a.elim f (fun v => atom K v.val)

def rowPower {V : Type} (b : V → ℕ) (a : Option V) := a.elim 0 b

/-- One specialization separates any prescribed finite exponent support
and makes multiplication by the resulting one-variable pencil injective
on polynomial vectors modulo the relations at every high label. -/
theorem kronecker_row (hc : IsCompact B) (hb : B ⊆ Set.Ici 0)
    (hj : Stable P J) (hle : J ≤ space K P B) (i : ι) (f : MvPolynomial ι K)
    (hf : f ∈ slice K (P i).body) :
    ∃ r : ℕ, ∀ s : Finset ((P i).verts → ℕ), ∃ (b : (P i).verts → ℕ), Set.InjOn (code b) (↑s) ∧
      ∀ n : ι →₀ ℕ, r ≤ n i → ∀ w : ℕ → MvPolynomial ι K, (∀ d, w d ∈ space K P B n) →
      (∃ N, ∀ d ≥ N, w d ∈ J n) →
      PencilKernel J i (rowAction (P i) f) (rowPower b) n w → ∀ d, w d ∈ J n := by
  obtain ⟨r,hr⟩ := common_annihilator hc hb hj hle i
  refine ⟨r,fun s => ?_⟩
  obtain ⟨_,_,b,_,hp,hi,he⟩ := kronecker_weights s
  have hbi : Function.Injective (rowPower b) := by
    rintro (_ | x) (_ | y) h
    · rfl
    · exact ((hp y).ne h).elim
    · exact ((hp x).ne' h).elim
    · exact congrArg some (hi h)
  have hA (a : Option (P i).verts) : rowAction (P i) f a ∈ slice K (P i).body := by
    cases a with
    | none => exact hf
    | some v => exact atom_mem _ (hull_mem v.property)
  refine ⟨b,he,?_⟩
  rintro n hn w hw ⟨N,hN⟩ hk
  exact pencil_injective (stable_space K P B) hj hA hbi r
    (fun m hm p h h' => hr m hm p h fun v hv => h' (some ⟨v,hv⟩)) N hn hw hN hk

end AlgebraicLifting.MixedVolume
