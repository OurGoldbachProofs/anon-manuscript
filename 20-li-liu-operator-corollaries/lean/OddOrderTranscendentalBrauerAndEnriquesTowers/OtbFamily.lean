import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbFamilyValue
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbCubicCertificates
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbWindowPrimes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers

namespace Cubic
open Eisen

theorem family_iff {L : List ℕ} (h : Places L) (hn : L.Nodup) :
    Family ℚ L ↔ 3 ∣ L.length := by
  refine ⟨fun hs => ?_,family_rational L⟩
  by_contra hk
  obtain ⟨F,b,t,c,e⟩ := family_value h hn hk hs
  have nf : reduce F ≠ 0 := t.trans_ne one_ne_zero
  obtain ⟨a,ha,eq⟩ := product_formula h (fun H => nf (by rw [H,map_zero])) b c nf
  rw [trace_unique h ha e,map_pow,t,one_pow] at eq
  have ho := orderOf_dvd_of_pow_eq_one eq
  have hw : reduce w ^ 3 = 1 := by rw [← map_pow,w_cube,map_one]
  rw [orderOf_eq_prime hw reduce_w] at ho
  exact hk ho

theorem family_wall {L : List ℕ} (h : Places L) (hn : L.Nodup) (hk : ¬3 ∣ L.length) :
    Family ℝ L ∧ (∀ p : ℕ, ∀ [Fact p.Prime], Family ℚ_[p] L) ∧ ¬Family ℚ L :=
  ⟨(family_everywhere h).1,(family_everywhere h).2,mt (family_iff h hn).mp hk⟩

def Outcome (L : List ℕ) (k : ℕ) : Prop :=
  Family ℝ L ∧ (∀ p : ℕ, ∀ [Fact p.Prime], Family ℚ_[p] L) ∧ (Family ℚ L ↔ 3 ∣ k)

theorem outcome {L : List ℕ} {k : ℕ} (h : Places L) (hn : L.Nodup) (hk : L.length = k) :
    Outcome L k :=
  ⟨(family_everywhere h).1,(family_everywhere h).2,by rw [family_iff h hn,hk]⟩

theorem concrete {k : ℕ} (hk : k ≤ 5) :
    Outcome (smallPrimes.take k) k ∧ Outcome (largePrimes.take k) k := by
  obtain ⟨hs,ns,ls,_⟩ := small_certificates hk
  obtain ⟨hb,nb,lb,_⟩ := large_certificates hk
  exact ⟨outcome hs ns ls,outcome hb nb lb⟩

theorem short_window {k X H : ℕ} (room : Window.Room k 18 6 X H) (h : Window.CubicERH X H) :
    ∃ L : List ℕ, L.Nodup ∧ L.length = k ∧
      (∀ q ∈ L, X < q ∧ q ≤ X+H) ∧ Places L ∧ Outcome L k := by
  obtain ⟨L,hn,hl,hL⟩ := Window.select_cubic room h
  have hp : Places L := fun q hq => (hL q hq).2.2
  exact ⟨L,hn,hl,fun q hq => ⟨(hL q hq).1,(hL q hq).2.1⟩,hp,outcome hp hn hl⟩

theorem smooth {F : Type*} [Field F] [CharZero F] {a b c d x y z t : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    3*a*x^2 ≠ 0 ∨ 3*b*y^2 ≠ 0 ∨ 3*c*z^2 ≠ 0 ∨ 3*d*t^2 ≠ 0 := by
  simpa [ha,hb,hc,hd] using h

end Cubic

end OddOrderTranscendentalBrauerAndEnriquesTowers
