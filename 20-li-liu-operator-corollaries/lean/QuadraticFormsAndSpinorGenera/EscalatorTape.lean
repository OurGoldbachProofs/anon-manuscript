import QuadraticFormsAndSpinorGenera.Escalator

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera
namespace Escalator

abbrev Witness := ℤ × ℤ × ℤ × ℤ × ℤ

def verify (stop : ℕ) : ℕ → List Witness → Bool
  | n, [] => n == stop
  | n, (x,y,z,a,b) :: tail => (Q x y z a b == (n:ℤ)) && verify stop (n+1) tail

theorem sound (stop : ℕ) (tape : List Witness) (i : ℕ)
    (h : verify stop i tape = true) (n : ℕ) (hi : i ≤ n) (hs : n < stop) :
    Represents n := by
  induction tape generalizing i with
  | nil =>
    simp only [verify, beq_iff_eq] at h
    omega
  | cons w ws ih =>
    obtain ⟨x,y,z,a,b⟩ := w
    simp only [verify, Bool.and_eq_true, beq_iff_eq] at h
    rcases hi.eq_or_lt with he|he
    · exact ⟨x,y,z,a,b,by rw [← he,h.1]⟩
    · exact ih _ h.2 he

def tape1 : List Witness := [
  (1,0,0,0,0), (0,1,0,0,0), (1,1,0,0,0), (0,0,1,0,0), (0,1,1,0,0),
  (-1,0,1,0,0), (0,-1,1,0,0), (0,2,0,0,0), (1,2,0,0,0), (0,2,1,0,0),
  (3,1,0,0,0), (2,2,0,0,0), (-2,-1,1,0,0), (0,-2,1,0,0), (1,0,2,0,0),
  (0,0,2,0,0), (3,2,0,0,0)]

theorem block1 : verify 18 1 tape1 = true := by decide +kernel

def tape18 : List Witness := [
  (0,3,0,0,0), (-1,0,2,0,0), (0,-1,2,0,0), (-1,3,1,0,0), (2,3,0,0,0),
  (-1,-1,2,0,0), (-2,0,2,0,0), (0,-3,1,0,0), (-3,-2,1,0,0), (1,-2,2,0,0),
  (0,-2,2,0,0), (0,0,0,1,0), (1,0,0,1,0), (0,1,0,1,0), (1,1,0,1,0),
  (0,0,1,1,0), (0,1,1,1,0)]

theorem block18 : verify 35 18 tape18 = true := by decide +kernel

def tape35 : List Witness := [
  (-1,0,1,1,0), (0,0,3,0,0), (0,2,0,1,0), (1,2,0,1,0), (0,2,1,1,0),
  (-1,0,3,0,0), (0,-1,3,0,0), (-2,-1,1,1,0), (0,-2,1,1,0), (1,0,2,1,0),
  (0,0,2,1,0), (-2,0,3,0,0), (0,3,0,1,0), (-1,0,2,1,0), (0,-1,2,1,0),
  (0,5,0,0,0), (1,5,0,0,0)]

theorem block35 : verify 52 35 tape35 = true := by decide +kernel

def tape52 : List Witness := [
  (-1,-1,2,1,0), (-2,0,2,1,0), (0,-3,1,1,0), (1,-4,2,0,0), (0,-4,2,0,0),
  (0,-2,2,1,0), (2,1,4,0,0), (1,1,4,0,0), (2,0,4,0,0), (0,4,0,1,0),
  (0,1,4,0,0), (1,0,3,1,0), (0,0,4,0,0), (0,0,3,1,0), (2,-1,4,0,0),
  (0,2,3,1,0), (-1,1,3,1,0)]

theorem block52 : verify 69 52 tape52 = true := by decide +kernel

def tape69 : List Witness := [
  (-1,0,3,1,0), (0,-1,3,1,0), (-1,2,3,1,0), (0,6,0,0,0), (1,6,0,0,0),
  (-1,-1,3,1,0), (-2,0,3,1,0), (-2,0,4,0,0), (1,-2,3,1,0), (0,5,1,1,0),
  (0,5,0,1,0), (0,-2,4,0,0), (3,6,0,0,0), (0,-6,1,0,0), (-3,0,3,1,0),
  (1,-4,2,1,0), (-3,0,4,0,0)]

theorem block69 : verify 86 69 tape69 = true := by decide +kernel

def tape86 : List Witness := [
  (5,4,0,1,0), (2,1,4,1,0), (1,1,4,1,0), (2,0,4,1,0), (1,0,4,1,0),
  (0,1,4,1,0), (0,-3,3,1,0), (0,0,4,1,0), (2,0,5,0,0), (0,7,1,0,0),
  (1,0,5,0,0), (0,1,5,0,0), (-1,0,4,1,0), (0,-1,4,1,0), (0,0,5,0,0),
  (0,6,0,1,0), (1,6,0,1,0)]

theorem block86 : verify 103 86 tape86 = true := by decide +kernel

def tape103 : List Witness := [
  (-1,1,5,0,0), (-1,-1,4,1,0), (-2,0,4,1,0), (-1,0,5,0,0), (0,-1,5,0,0),
  (-1,-5,2,1,0), (0,-2,4,1,0), (3,6,0,1,0), (-2,1,5,0,0), (0,-4,4,0,0),
  (-1,-1,5,0,0), (-2,0,5,0,0), (-5,-1,4,0,0), (0,0,0,2,0), (1,0,0,2,0),
  (0,1,0,2,0), (1,1,0,2,0)]

theorem block103 : verify 120 103 tape103 = true := by decide +kernel

def tape120 : List Witness := [
  (0,0,1,2,0), (0,1,1,2,0), (-1,0,1,2,0), (0,-1,1,2,0), (0,2,0,2,0),
  (1,2,0,2,0), (0,2,1,2,0), (3,1,0,2,0), (2,2,0,2,0), (0,0,5,1,0),
  (0,-2,1,2,0), (1,0,2,2,0), (0,0,2,2,0), (3,2,0,2,0), (0,3,0,2,0),
  (-1,0,2,2,0), (0,-1,2,2,0)]

theorem block120 : verify 137 120 tape120 = true := by decide +kernel

def tape137 : List Witness := [
  (-1,3,1,2,0), (2,3,0,2,0), (-1,-1,2,2,0), (-2,0,2,2,0), (0,-3,1,2,0),
  (-3,-2,1,2,0), (1,-2,2,2,0), (0,0,6,0,0), (0,0,0,0,1), (1,0,0,0,1),
  (0,1,0,0,1), (1,1,0,0,1), (0,0,1,0,1), (0,1,1,0,1), (-1,0,1,0,1),
  (0,-1,1,0,1), (0,2,0,0,1)]

theorem block137 : verify 154 137 tape137 = true := by decide +kernel

def tape154 : List Witness := [
  (1,2,0,0,1), (0,2,1,0,1), (3,1,0,0,1), (2,2,0,0,1), (-2,-1,1,0,1),
  (0,-2,1,0,1), (1,0,2,0,1), (0,0,2,0,1), (3,2,0,0,1), (0,3,0,0,1),
  (-1,0,2,0,1), (0,-1,2,0,1), (-1,3,1,0,1), (2,3,0,0,1), (-1,-1,2,0,1),
  (-2,0,2,0,1), (0,-3,1,0,1)]

theorem block154 : verify 171 154 tape154 = true := by decide +kernel

def tape171 : List Witness := [
  (-3,-2,1,0,1), (1,-2,2,0,1), (0,-2,2,0,1), (0,0,0,1,1), (1,0,0,1,1),
  (0,1,0,1,1), (1,1,0,1,1), (0,0,1,1,1), (0,1,1,1,1), (-1,0,1,1,1),
  (0,0,3,0,1), (0,2,0,1,1), (1,2,0,1,1), (0,2,1,1,1), (-1,0,3,0,1),
  (0,-1,3,0,1), (-2,-1,1,1,1)]

theorem block171 : verify 188 171 tape171 = true := by decide +kernel

def tape188 : List Witness := [
  (0,-2,1,1,1), (1,0,2,1,1), (0,0,2,1,1), (-2,0,3,0,1), (0,3,0,1,1),
  (-1,0,2,1,1), (0,-1,2,1,1), (0,5,0,0,1), (0,0,7,0,0), (-1,-1,2,1,1),
  (-2,0,2,1,1), (0,-3,1,1,1), (1,-4,2,0,1), (0,-4,2,0,1), (0,-2,2,1,1),
  (2,1,4,0,1), (1,1,4,0,1)]

theorem block188 : verify 205 188 tape188 = true := by decide +kernel

def tape205 : List Witness := [
  (2,0,4,0,1), (0,4,0,1,1), (0,1,4,0,1), (1,0,3,1,1), (0,0,4,0,1),
  (0,0,3,1,1), (2,-1,4,0,1), (0,2,3,1,1), (-1,1,3,1,1), (-1,0,3,1,1),
  (0,-1,3,1,1), (0,0,5,2,0), (0,6,0,0,1), (1,6,0,0,1), (-1,-1,3,1,1),
  (-2,0,3,1,1), (-2,0,4,0,1)]

theorem block205 : verify 222 205 tape205 = true := by decide +kernel

def tape222 : List Witness := [
  (-1,0,5,2,0), (0,5,1,1,1), (0,5,0,1,1), (0,-2,4,0,1), (3,6,0,0,1),
  (0,-6,1,0,1), (-3,0,3,1,1), (1,-4,2,1,1), (-3,0,4,0,1), (5,4,0,1,1),
  (2,1,4,1,1), (1,1,4,1,1), (2,0,4,1,1), (1,0,4,1,1), (0,1,4,1,1),
  (0,-3,3,1,1), (0,0,4,1,1)]

theorem block222 : verify 239 222 tape222 = true := by decide +kernel

def tape239 : List Witness := [
  (2,0,5,0,1), (0,7,1,0,1), (1,0,5,0,1), (0,1,5,0,1), (-1,0,4,1,1),
  (0,-1,4,1,1), (0,0,5,0,1), (0,6,0,1,1), (1,6,0,1,1), (-1,1,5,0,1),
  (-1,-1,4,1,1), (-2,0,4,1,1), (-1,0,5,0,1), (0,-1,5,0,1), (-1,-5,2,1,1),
  (0,-2,4,1,1), (1,0,6,2,0)]

theorem block239 : verify 256 239 tape239 = true := by decide +kernel

def tape256 : List Witness := [
  (0,0,8,0,0), (0,-4,4,0,1), (-1,-1,5,0,1), (-2,0,5,0,1), (0,0,6,2,0),
  (0,0,0,2,1), (1,0,0,2,1), (0,1,0,2,1), (1,1,0,2,1), (0,0,1,2,1),
  (0,1,1,2,1), (-1,0,1,2,1), (0,-1,1,2,1), (0,2,0,2,1), (1,2,0,2,1),
  (0,2,1,2,1), (3,1,0,2,1)]

theorem block256 : verify 273 256 tape256 = true := by decide +kernel

def tape273 : List Witness := [
  (2,2,0,2,1), (0,0,5,1,1), (0,-2,1,2,1), (1,0,2,2,1), (0,0,2,2,1),
  (3,2,0,2,1), (0,3,0,2,1), (-1,0,2,2,1), (0,-1,2,2,1), (-1,3,1,2,1),
  (2,3,0,2,1), (-1,-1,2,2,1), (-2,0,2,2,1), (0,-3,1,2,1), (-3,-2,1,2,1),
  (1,-2,2,2,1), (0,0,6,0,1)]

theorem block273 : verify 290 273 tape273 = true := by decide +kernel

theorem below290 (n : ℕ) (hn : 1 ≤ n) (hu : n < 290) : Represents n := by
  by_cases h1 : n < 18
  · exact sound 18 tape1 1 block1 n (by omega) h1
  by_cases h18 : n < 35
  · exact sound 35 tape18 18 block18 n (by omega) h18
  by_cases h35 : n < 52
  · exact sound 52 tape35 35 block35 n (by omega) h35
  by_cases h52 : n < 69
  · exact sound 69 tape52 52 block52 n (by omega) h52
  by_cases h69 : n < 86
  · exact sound 86 tape69 69 block69 n (by omega) h69
  by_cases h86 : n < 103
  · exact sound 103 tape86 86 block86 n (by omega) h86
  by_cases h103 : n < 120
  · exact sound 120 tape103 103 block103 n (by omega) h103
  by_cases h120 : n < 137
  · exact sound 137 tape120 120 block120 n (by omega) h120
  by_cases h137 : n < 154
  · exact sound 154 tape137 137 block137 n (by omega) h137
  by_cases h154 : n < 171
  · exact sound 171 tape154 154 block154 n (by omega) h154
  by_cases h171 : n < 188
  · exact sound 188 tape171 171 block171 n (by omega) h171
  by_cases h188 : n < 205
  · exact sound 205 tape188 188 block188 n (by omega) h188
  by_cases h205 : n < 222
  · exact sound 222 tape205 205 block205 n (by omega) h205
  by_cases h222 : n < 239
  · exact sound 239 tape222 222 block222 n (by omega) h222
  by_cases h239 : n < 256
  · exact sound 256 tape239 239 block239 n (by omega) h239
  by_cases h256 : n < 273
  · exact sound 273 tape256 256 block256 n (by omega) h256
  exact sound 290 tape273 273 block273 n (by omega) hu

theorem truant290 : (∀ n, 1 ≤ n → n < 290 → Represents n) ∧ ¬ Represents 290 :=
  ⟨below290, miss290⟩

end Escalator
end QuadraticFormsAndSpinorGenera
