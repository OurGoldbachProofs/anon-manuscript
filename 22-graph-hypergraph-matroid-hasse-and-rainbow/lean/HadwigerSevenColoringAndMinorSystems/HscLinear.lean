module

public import HadwigerSevenColoringAndMinorSystems.HscReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace HadwigerSevenColoringAndMinorSystems

variable {V W : Type} {G : SimpleGraph V} {s k : ℕ}

/-- Product coloring for an arbitrary contraction partition. -/
theorem product_palette (f : V → W) (outer : (quotientGraph G f).Colorable k)
    (inside : V → Fin s)
    (localGood : ∀ x y, f x = f y → G.Adj x y → inside x ≠ inside y) :
    G.Colorable (k*s) := by
  obtain ⟨c⟩ := outer
  let d := fun x => (c (f x), inside x)
  have ok : ∀ {x y}, G.Adj x y → d x ≠ d y := by
    intro x y e eq
    by_cases h : f x = f y
    · exact localGood x y h e (congrArg Prod.snd eq)
    exact c.valid ⟨h, x, y, rfl, rfl, e⟩ (congrArg Prod.fst eq)
  have color : G.Colorable (Fintype.card (Fin k × Fin s)) :=
    (SimpleGraph.Coloring.mk d ok).colorable
  simpa using color

def BlockBound (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ U : Finset V, U.Nonempty → Linked G.Adj (U : Set V) → Paint G U 3 → U.card ≤ k

theorem third_palette [DecidableEq V] {P S : Finset V}
    (bip : Paint G P 2) (stable : Stable G S) : Paint G (P ∪ S) 3 := by
  obtain ⟨c, hc⟩ := bip
  let d := fun x => if x ∈ P then (c x).castSucc else (2 : Fin 3)
  refine ⟨d, ?_⟩
  intro x hx y hy e eq
  by_cases a : x ∈ P <;> by_cases b : y ∈ P <;> simp only [d, a, b, ↓reduceIte] at eq
  · exact hc x a y b e (Fin.ext (congrArg (@Fin.val 3) eq))
  · have t := congrArg Fin.val eq
    simp only [Fin.val_castSucc, show (2 : Fin 3).val = 2 from rfl] at t
    omega
  · have t := congrArg Fin.val eq
    simp only [Fin.val_castSucc, show (2 : Fin 3).val = 2 from rfl] at t
    omega
  exact stable x ((Finset.mem_union.mp hx).resolve_left a)
    y ((Finset.mem_union.mp hy).resolve_left b) e

theorem stable_trace_bound (h : BlockBound G k) {P S : Finset V}
    (nonempty : P.Nonempty) (connected : Linked G.Adj (P : Set V))
    (bip : Paint G P 2) (stable : Stable G S)
    (covered : ∀ x ∈ S, x ∈ P ∨ ∃ y ∈ P, G.Adj x y) : S.card ≤ k := by
  classical
  have close : ∀ x ∈ P ∪ S, ∃ y ∈ P, x = y ∨ G.Adj x y := by
    intro x hx
    rcases Finset.mem_union.mp hx with a | b
    · exact ⟨x, a, .inl rfl⟩
    rcases covered x b with a | ⟨y, hy, e⟩
    · exact ⟨x, a, .inl rfl⟩
    exact ⟨y, hy, .inr e⟩
  have joined : Linked G.Adj (↑(P ∪ S : Finset V) : Set V) := by
    intro Q step x hx y hy qx
    obtain ⟨a, ha, ax⟩ := close x hx
    obtain ⟨b, hb, by'⟩ := close y hy
    have inc : ∀ i ∈ P, i ∈ P ∪ S := fun _ hi => Finset.mem_union.mpr (.inl hi)
    have qa : Q a := ax.elim (fun e => e ▸ qx) (fun e => step x hx a (inc a ha) e qx)
    have qb := connected Q (fun u hu v hv => step u (inc u hu) v (inc v hv)) a ha b hb qa
    exact by'.elim (fun e => e.symm ▸ qb) (fun e => step b (inc b hb) y hy e.symm qb)
  exact (Finset.card_le_card Finset.subset_union_right).trans
    (h _ (nonempty.mono Finset.subset_union_left) joined (third_palette bip stable))

/-- Pick a valid woven size between t and 3t/2 from T, 2T/3, 4T/9.
The power-of-three assumption is used only for the stated divisibilities. -/
theorem woven_scale {t T : ℕ} (low : t ≤ T) (high : T ≤ 3*t)
    (d3 : 3 ∣ T) (d9 : 9*t ≤ 4*T → 9 ∣ T) :
    ∃ a : ℕ, t ≤ a ∧ 2*a ≤ 3*t ∧ (a = T ∨ 3*a = 2*T ∨ 9*a = 4*T) := by
  by_cases last : 9*t ≤ 4*T
  · obtain ⟨m, hm⟩ := d9 last
    exact ⟨4*m, by omega, by omega, .inr (.inr (by omega))⟩
  by_cases mid : 3*t ≤ 2*T
  · obtain ⟨m, hm⟩ := d3
    exact ⟨2*m, by omega, by omega, .inr (.inl (by omega))⟩
  exact ⟨T, low, by omega, .inl rfl⟩

/-- Coefficients of 1 and of the nonnegative separation parameter. -/
theorem separator_coefficients {t T a : ℕ} (high : T ≤ 3*t) (cap : 2*a ≤ 3*t) :
    T + 276*a + 6*a ≤ 426*t ∧ 276*a ≤ 426*t ∧ 7*a ≤ 426*t := by
  omega

theorem exponent_schedule : 2*19^4 > 5*5*10^4 ∧ 2*19^3 < 5*5*10^3 ∧
    4^9 < 15*3^9 ∧ 15*3^10 ≤ 4^10 := by decide

theorem cheaper_step {C D : ℕ} (hD : 1 ≤ D) :
    2*(3*C + 426*(D*(1+C))) < 2*(2*C + 19683*(D*(1+C))) := by
  have h : 1+C ≤ D*(1+C) := Nat.le_mul_of_pos_left _ hD
  omega

end HadwigerSevenColoringAndMinorSystems
