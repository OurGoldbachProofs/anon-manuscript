module
public import LorentzianMatroidExpansion.SharpSupport
public import LorentzianMatroidExpansion.SharpCorrelation

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LorentzianMatroidExpansion.Sharp

noncomputable section

/-- A weighted cubic on the bases of the rank-three uniform matroid on five points. -/
def pairData (s : Multiset (Fin 5)) : ℕ :=
  if s.Nodup then (if 0 ∈ s ∧ 1 ∈ s then 4 else 1) else 0

def pairTable : Table (Fin 5) := fun s => pairData s

theorem pairSupport (s : Multiset (Fin 5)) : 0 < pairTable s ↔ s.Nodup := by
  unfold pairTable pairData
  split_ifs <;> simp_all

theorem pairEntry (i j k : Fin 5) : pairTable (i ::ₘ j ::ₘ {k}) = (rayWeight i j k : ℝ) := by
  have v : ∀ a b c, pairData (a ::ₘ b ::ₘ {c}) = rayWeight a b c := by decide +kernel
  exact congrArg (fun w : ℕ => (w : ℝ)) (v i j k)

theorem pairHessian (i : Fin 5) : hess pairTable {i} = rayLink i := by
  funext j k
  rw [hess, pairEntry, raySym.2 j k i, raySym.1 j i k]
  rfl

theorem pairLorentzian : Lorentzian 3 pairTable where
  nn _ := Nat.cast_nonneg _
  exch := boxExchange (fun _ => 1) fun s _ => (pairSupport s).trans Multiset.nodup_iff_count_le_one
  test s hs := by
    obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp (show s.card = 1 by omega)
    rw [pairHessian]
    exact rayOnePos i

def pairValue (x : Vec (Fin 5)) : ℝ := mix pairTable [x,x,x] 0 / 6

def pairFirst (i : Fin 5) (x : Vec (Fin 5)) : ℝ := mix (slot pairTable i) [x,x] 0 / 2

def pairSecond (i j : Fin 5) (x : Vec (Fin 5)) : ℝ :=
  mix (slot (slot pairTable i) j) [x] 0

set_option maxHeartbeats 1600000 in
theorem pairMasses :
    pairValue 1 = 19 ∧ pairFirst 0 1 = 15 ∧ pairFirst 1 1 = 15 ∧ pairSecond 0 1 1 = 12 := by
  simp only [pairValue, pairFirst, pairSecond, mix_cons, mix_nil, deriv, slot, Multiset.cons_zero,
    pairEntry, Pi.one_apply, one_mul]
  norm_num [Fin.sum_univ_succ, rayWeight]

theorem pairRatios :
    pairFirst 0 1 / pairValue 1 = rayProb (containsPoint 0) ∧
    pairFirst 1 1 / pairValue 1 = rayProb (containsPoint 1) ∧
    pairSecond 0 1 1 / pairValue 1 = rayProb both := by
  obtain ⟨m, a, b, c⟩ := pairMasses
  obtain ⟨h, h₀, h₁, h₂⟩ := rayCounts
  norm_num [rayProb, m, a, b, c, h, h₀, h₁, h₂]

theorem lorentzianViolatesRayleigh :
    Lorentzian 3 pairTable ∧
    pairFirst 0 1 * pairFirst 1 1 < pairValue 1 * pairSecond 0 1 1 ∧
    0 < rayProb both - rayProb (containsPoint 0) * rayProb (containsPoint 1) := by
  obtain ⟨m, a, b, c⟩ := pairMasses
  exact ⟨pairLorentzian, by norm_num [m, a, b, c], by rw [rayCovariance]; norm_num⟩

end

end LorentzianMatroidExpansion.Sharp
