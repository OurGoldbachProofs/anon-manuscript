import GraphMatroidExtCore.PGroupRainbow

namespace GraphMatroidExt
variable {G : Type*} [Group G] [Finite G]

def profile (S F : Set (G →* G)) (u : G → G) :=
  accepts S u ∧ ∀ s ∈ F, ¬ passes s u

theorem profileLift {d : ℕ} (base : ∀ S : Set (G →* G), d ∣ Nat.card {u // accepts S u})
    (S F : Set (G →* G)) : d ∣ Nat.card {u // profile S F u} := by
  classical
  have hF : F.Finite := by
    let _ : Finite (G →* G) := Finite.of_injective (fun f : G →* G => (f : G → G))
      (fun _ _ e => MonoidHom.ext (congrFun e))
    exact Set.toFinite _
  induction F, hF using Set.Finite.induction_on generalizing S with
  | empty =>
    simpa [profile] using base S
  | @insert a F _ _ ih =>
    let P := profile S F
    let Q := fun u : G → G => passes a u
    have eq : Nat.card {u // P u} = Nat.card {u // P u ∧ Q u} +
        Nat.card {u // P u ∧ ¬ Q u} := by
      rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P Q),
        ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P (fun u => ¬ Q u)),
        ← Nat.card_sum, Nat.card_congr (Equiv.sumCompl (fun u : {u // P u} => Q u.val))]
    have e : Nat.card {u // profile S (insert a F) u} = Nat.card {u // P u ∧ ¬ Q u} := by
      apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      simp [P,Q,profile,and_left_comm,and_comm]
    rw [e]
    have h : d ∣ Nat.card {u // P u ∧ Q u} := by
      have he : Nat.card {u // P u ∧ Q u} = Nat.card {u // profile (insert a S) F u} := by
        apply Nat.card_congr
        apply Equiv.subtypeEquivRight
        simp [P,Q,profile,accepts,and_left_comm,and_comm]
      rw [he]
      exact ih _
    exact (Nat.dvd_add_iff_right h).mpr (eq ▸ ih S)

theorem nonabelianProfile {p : ℕ} [Fact p.Prime] (h : IsPGroup p G)
    (hn : ¬ IsMulCommutative G) (S F : Set (G →* G)) :
    Nat.card G * p ∣ Nat.card {u // profile S F u} :=
  profileLift (noncommutativePrime h hn) S F

theorem higherProfile {A : Type*} [CommGroup A] [Finite A] {p : ℕ} [Fact p.Prime]
    (h : IsPGroup p A) (large : ∃ a : A, a ^ p ≠ 1) (S F : Set (A →* A)) :
    Nat.card A * p ∣ Nat.card {u // profile S F u} :=
  profileLift (abelianPrime h large) S F

end GraphMatroidExt
