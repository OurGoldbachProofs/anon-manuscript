import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbCubicSmooth
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbFamilyPadic
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbComparison

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Three
variable {L : List ℕ}

theorem pole {K : Type*} [Field K] (h : Cubic.Family K L) : Total3 L K :=
  ⟨none,one_ne_zero,h⟩

theorem exact_divisibility (h : Cubic.Places L) (n : L.Nodup) :
    Total3 L ℚ ↔ 3 ∣ L.length := by
  rw [← Cubic.family_iff h n]
  refine ⟨?_,pole⟩
  rintro ⟨T,b,f⟩
  rw [Base.rational b] at f
  exact f

def Outcome (L : List ℕ) (k : ℕ) :=
  Total3 L ℝ ∧ (∀ p : ℕ, ∀ [Fact p.Prime], Total3 L ℚ_[p]) ∧ (Total3 L ℚ ↔ 3 ∣ k)

theorem allPlaces (h : Cubic.Places L) (n : L.Nodup) {k : ℕ} (e : L.length = k) :
    Outcome L k :=
  ⟨pole (Cubic.family_real L),fun p _ => pole (Cubic.family_padic h p),
    e ▸ exact_divisibility h n⟩

theorem concrete {k : ℕ} (hk : k ≤ 5) :
    Outcome (Cubic.smallPrimes.take k) k ∧ Outcome (Cubic.largePrimes.take k) k := by
  obtain ⟨a,b,c,_⟩ := Cubic.small_certificates hk
  obtain ⟨d,e,f,_⟩ := Cubic.large_certificates hk
  exact ⟨allPlaces a b c,allPlaces d e f⟩

theorem window {k X H : ℕ} (room : Window.Room k 18 6 X H) (erh : Window.CubicERH X H) :
    ∃ L : List ℕ, L.Nodup ∧ L.length=k ∧ (∀ p ∈ L, X<p ∧ p≤X+H) ∧
      Cubic.Places L ∧ Outcome L k := by
  obtain ⟨L,n,e,h⟩ := Window.select_cubic room erh
  have a : Cubic.Places L := fun p m => (h p m).2.2
  exact ⟨L,n,e,fun p m => ⟨(h p m).1,(h p m).2.1⟩,a,allPlaces a n e⟩

structure Fibre (L : List ℕ) where
  realPoint : {v : Fin 4 → ℝ // v 0 ^ 3 + (L.prod^2:ℕ)*v 1 ^ 3 +
    (L.prod*2^(L.length%3):ℕ)*v 2 ^ 3 + ((2^(L.length%3))^2:ℕ)*v 3 ^ 3 = 0 ∧
    (v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0)}
  finitePoint : Cubic.FamilyAdeles L

theorem separation {X : Type} (h : Cubic.Places L) (n : L.Nodup) (k : ¬3 ∣ L.length)
    (g : Comparison.Lefschetz (Fibre L) X) :
    ¬Total3 L ℚ ∧ (∅ : Set X) ⊂ Comparison.survives g ∧
    ∀ P : Fibre L, Window.fraction 3 (Cubic.familyLocalSum h P.finitePoint) =
      ↑((L.length:ℚ)/3) ∧ Window.fraction 3 (Cubic.familyLocalSum h P.finitePoint) ≠ 0 := by
  obtain ⟨x,y,z,w,e,hz⟩ := Cubic.family_real L
  rw [one_mul] at e
  obtain ⟨P⟩ := Cubic.local_family_exists h k
  let a : Fibre L := ⟨⟨![x,y,z,w],e,hz⟩,P⟩
  exact ⟨mt (exact_divisibility h n).mp k,Set.empty_ssubset.mpr ⟨_,Comparison.liftAll g a⟩,
    fun u => Cubic.familyLocalSum_circle h n k u.finitePoint⟩
end Three

end OddOrderTranscendentalBrauerAndEnriquesTowers
