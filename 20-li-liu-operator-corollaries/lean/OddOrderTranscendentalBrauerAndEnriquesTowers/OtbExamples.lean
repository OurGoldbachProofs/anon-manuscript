import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbShortWindows
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbLucasTrees

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Certificates

open Family PrimeWindow

def small : List ℕ := [101,103,107,109,113,127,131]

def large : List ℕ := [1152921504606847291,1152921504606847301,1152921504606847711,
  1152921504606848377,1152921504606848701,1152921504606848857,1152921504606849139]

theorem small_valid : Valid small 7 100 32 := by
  refine ⟨by decide, rfl, ?_⟩
  have hp : ∀ q ∈ small, q.Prime := by
    simp only [small,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
    exact ⟨lucas_101,lucas_103,lucas_107,lucas_109,lucas_113,lucas_127,lucas_131⟩
  have hw : ∀ q ∈ small, 100 < q ∧ q ≤ 100+32 := by decide
  exact fun q h => ⟨(hw q h).1,(hw q h).2,hp q h⟩

theorem large_valid : Valid large 7 (2^60) 2200 := by
  refine ⟨by decide, rfl, ?_⟩
  have hp : ∀ q ∈ large, q.Prime := by
    simp only [large,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
    exact ⟨lucas_1152921504606847291,lucas_1152921504606847301,lucas_1152921504606847711,
      lucas_1152921504606848377,lucas_1152921504606848701,lucas_1152921504606848857,
      lucas_1152921504606849139⟩
  have hw : ∀ q ∈ large, 2^60 < q ∧ q ≤ 2^60+2200 := by decide
  exact fun q h => ⟨(hw q h).1,(hw q h).2,hp q h⟩

def two : Data 2 := ⟨5,7,17,110992,by decide,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide,by decide,by decide⟩
def three : Data 3 := ⟨7,17,31,481491,by decide,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide,by decide,by decide⟩
def five : Data 5 := ⟨11,2,13,17250,by decide,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide,by decide,by decide⟩
def seven : Data 7 := ⟨29,2,31,611226,by decide,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide,by decide,by decide⟩

def Both {ℓ : ℕ} [Fact ℓ.Prime] (D : Data ℓ) : Prop :=
  ∀ k ≤ 7, Valid (small.take k) k 100 32 ∧ Valid (large.take k) k (2^60) 2200 ∧
    Result D (small.take k) k ∧ Result D (large.take k) k ∧
    (¬ℓ ∣ k → ¬Soluble D (small.take k) ℚ ∧ ¬Soluble D (large.take k) ℚ) ∧
    (k = ℓ → Soluble D (small.take k) ℚ ∧ Soluble D (large.take k) ℚ)

theorem both {ℓ : ℕ} [Fact ℓ.Prime] (D : Data ℓ) : Both D := by
  intro k hk
  have hv {L X H} (h : Valid L 7 X H) : Valid (L.take k) k X H :=
    ⟨h.1.sublist (List.take_sublist _ _), List.length_take_of_le (h.2.1.symm ▸ hk),
      fun p hp => h.2.2 p (List.mem_of_mem_take hp)⟩
  have a := hv small_valid
  have b := hv large_valid
  have u := realize D _ a.2.1
  have v := realize D _ b.2.1
  exact ⟨a,b,u,v,fun h => ⟨mt u.1.mp h,mt v.1.mp h⟩,
    fun h => ⟨u.1.mpr (h.symm ▸ dvd_rfl),v.1.mpr (h.symm ▸ dvd_rfl)⟩⟩

local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance primeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem four_orders : Both two ∧ Both three ∧ Both five ∧ Both seven :=
  ⟨both _,both _,both _,both _⟩

end Certificates
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
