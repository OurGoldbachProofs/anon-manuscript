import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbProducts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Tower
abbrev Fibre (M : List Block) (L : List ℕ) := ∀ b : Block, b ∈ M → Family.Adeles b.data L

def combine : (M : List Block) → (L : List ℕ) → Fibre M L → Circle
  | [],_,_ => 0
  | b::t,L,z =>
    (b.p.gcdB (order t)) • Family.pairing b.data L (z b List.mem_cons_self) +
    (b.p.gcdA (order t)) • combine t L (fun c h => z c (List.mem_cons_of_mem _ h))

theorem order_pos (M : List Block) : 0 < order M := by
  induction M with
  | nil => exact Nat.one_pos
  | cons b _ ih => exact Nat.mul_pos b.prime.out.pos ih

theorem bezout {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c : a.Coprime b) (k : ℕ) :
    (a.gcdB b : ℚ) * (k/a:ℚ) + (a.gcdA b : ℚ) * (k/b:ℚ) = k/((a:ℚ)*b) := by
  have h := Nat.gcd_eq_gcd_ab a b
  rw [c.gcd_eq_one,Int.natCast_one] at h
  have e : (1:ℚ) = a*(a.gcdA b:ℚ)+b*(a.gcdB b:ℚ) := by exact_mod_cast h
  field_simp
  linear_combination -(k:ℚ)*e

variable {M : List Block} {d : ℕ} {L : List ℕ}

theorem combined (h : Separate M) (z : Fibre M L) :
    combine M L z=↑(L.length/order M:ℚ) := by
  induction M with
  | nil =>
    change (0:Circle)=↑(L.length/1:ℚ)
    exact ((fraction_zero 1 _).mpr (one_dvd _)).symm
  | cons b t ih =>
    have cp : b.p.Coprime (order t) := Nat.coprime_list_prod_right_iff.mpr (by
      intro q hq
      obtain ⟨v,m,rfl⟩ := List.mem_map.mp hq
      exact (List.pairwise_cons.mp (pairwise h)).1 _ m)
    have s : Separate t := (List.nodup_cons.mp h).2
    rw [combine,Family.pairing_value,ih s,← AddCircle.coe_zsmul,← AddCircle.coe_zsmul,
      ← AddCircle.coe_add,zsmul_eq_mul,zsmul_eq_mul,bezout b.prime.out.pos (order_pos _) cp]
    rw [show order (b::t)=b.p*order t from rfl,Nat.cast_mul]

theorem detects (h : Separate M) (z : Fibre M L) : combine M L z=0 ↔ order M ∣ L.length := by
  have : NeZero (order M) := ⟨(order_pos M).ne'⟩
  rw [combined h,fraction_zero]

theorem separation {X : Type} (h : Separate M) (hd : 3*M.length ≤ d)
    (k : ¬order M ∣ L.length) (g : Comparison.Lefschetz (Fibre M L) X) :
    Cycles.Index (fun E => TotalDim d M L E.K)=1 ∧
    (∅ : Set X) ⊂ Comparison.survives g ∧ ¬TotalDim d M L ℚ ∧
    ∀ z, combine M L z=↑(L.length/order M:ℚ) ∧ combine M L z ≠ 0 := by
  let z : Fibre M L := fun b _ => Classical.choice (Family.adeles_exist b.data L)
  exact ⟨totalIndex hd L,Set.empty_ssubset.mpr ⟨_,Comparison.liftAll g z⟩,
    mt (allPlaces h hd L).2.2.mp k,fun w => ⟨combined h w,mt (detects h w).mp k⟩⟩

theorem window {k X H : ℕ} (h : Separate M) (hd : 3*M.length ≤ d)
    (room : PrimeWindow.Room k X H) (e : PrimeWindow.Endpoints X H) :
    ∃ L, PrimeWindow.Valid L k X H ∧ Outcome d M L k ∧
      Cycles.Index (fun E => TotalDim d M L E.K)=1 := by
  obtain ⟨l,v⟩ := PrimeWindow.select_list room e
  exact ⟨l,v,v.2.1 ▸ allPlaces h hd l,totalIndex hd l⟩

open Certificates
def six : List Block := [⟨2,two⟩,⟨3,three⟩]

theorem prefixes {k : ℕ} (hk : k ≤ 7) (d : ℕ) (hd : 6 ≤ d) :
    PrimeWindow.Valid (small.take k) k 100 32 ∧ PrimeWindow.Valid (large.take k) k (2^60) 2200 ∧
    Outcome d six (small.take k) k ∧ Outcome d six (large.take k) k ∧
    (TotalDim d six (small.take k) ℚ ↔ k=0 ∨ k=6) ∧
    (TotalDim d six (large.take k) ℚ ↔ k=0 ∨ k=6) := by
  obtain ⟨a,b,_⟩ := both two k hk
  have f : Separate six := by change ([2,3] : List ℕ).Nodup; decide
  have v : Outcome d six (small.take k) k := by simpa only [a.2.1] using allPlaces f hd (small.take k)
  have w : Outcome d six (large.take k) k := by simpa only [b.2.1] using allPlaces f hd (large.take k)
  have e : order six ∣ k ↔ k=0 ∨ k=6 := by change 6 ∣ k ↔ _; omega
  exact ⟨a,b,v,w,v.2.2.trans e,w.2.2.trans e⟩

theorem dimensions (d : ℕ) (h : 3 ≤ d) (b : Block) (L : List ℕ) :
    Outcome d [b] L L.length ∧ Cycles.Index (fun E => TotalDim d [b] L E.K)=1 :=
  ⟨allPlaces (by simp [Separate]) h L,totalIndex h L⟩
end Tower
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
