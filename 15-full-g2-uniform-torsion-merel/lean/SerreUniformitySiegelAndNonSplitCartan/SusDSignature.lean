import SerreUniformitySiegelAndNonSplitCartan.SusInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

open Matrix
set_option maxHeartbeats 800000

theorem proper_orbit_size {n d : ℕ} (h : d ∣ n) (hd : d < n) :
    2*d = n ∨ 3*d = n ∨ 4*d = n ∨ 5*d = n ∨ 6*d ≤ n := by
  obtain ⟨r,hr⟩ := h
  rw [mul_comm] at hr
  by_cases e : 6 ≤ r
  · exact Or.inr (Or.inr (Or.inr (Or.inr (hr ▸ Nat.mul_le_mul_right d e))))
  interval_cases r <;> (try simp at hr) <;> omega

theorem proper_orbit_half {n d : ℕ} (h : d ∣ n) (hd : d < n) : 2*d ≤ n := by
  have := proper_orbit_size h hd
  omega

theorem half_pair {n b c : ℕ} (hb : 60 < b ∧ b < n ∧ b ∣ n)
    (hc : 60 < c ∧ c < n ∧ c ∣ n) : 2*b+2*c ≠ n+4 := by
  have db := proper_orbit_size hb.2.2 hb.2.1
  have dc := proper_orbit_size hc.2.2 hc.2.1
  have h1 := hb.1
  have h2 := hc.1
  clear hb hc
  rcases db with e|e|e|e|e <;> omega

theorem half_or_third {n a : ℕ} (h : 60 < a ∧ a < n ∧ a ∣ n) : 2*a = n ∨ 3*a ≤ n := by
  have := proper_orbit_size h.2.2 h.2.1
  omega

theorem three_orbits {n a b c : ℕ}
    (ha : 60 < a ∧ a < n ∧ a ∣ n)
    (hb : 60 < b ∧ b < n ∧ b ∣ n)
    (hc : 60 < c ∧ c < n ∧ c ∣ n) : a + b + c ≠ n + 2 := by
  have ea := half_pair hb hc
  have eb := half_pair ha hc
  have ec := half_pair ha hb
  have da := half_or_third ha
  have db := half_or_third hb
  have dc := half_or_third hc
  clear ha hb hc
  omega

theorem short_orbit {n : ℕ} (hn : 60 < n) (ds : List ℕ)
    (hd : ∀ d ∈ ds, d ∣ n)
    (he : (ds.map (fun d => n - d)).sum + 2 = 2 * n) : ∃ d ∈ ds, d ≤ 60 := by
  by_contra! h
  let l := ds.filter (· < n)
  have hh : ∀ d ∈ l, 60 < d ∧ d < n ∧ d ∣ n := by
    intro d hh
    simp [l] at hh
    exact ⟨h d hh.1,hh.2,hd d hh.1⟩
  have hf : ∀ t : List ℕ, ((t.filter (· < n)).map (fun d => n - d)).sum =
      (t.map (fun d => n - d)).sum := by
    intro t
    induction t with
    | nil => rfl
    | cons x t ih =>
      by_cases hx : x < n
      · simp [hx,ih]
      · simp [hx,ih,Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hx)]
  have eq : (l.map (fun d => n - d)).sum + 2 = 2 * n := by rw [hf,he]
  clear he h hd
  generalize l = u at eq hh
  match u with
  | [] => simp at eq; omega
  | [a] => simp at eq; omega
  | [a,b] => simp at eq hh; omega
  | [a,b,c] =>
    simp at eq hh
    exact three_orbits hh.1 hh.2.1 hh.2.2 (by omega)
  | a :: b :: c :: d :: t =>
    simp at eq hh
    have ha := proper_orbit_half hh.1.2.2 hh.1.2.1
    have hb := proper_orbit_half hh.2.1.2.2 hh.2.1.2.1
    have hc := proper_orbit_half hh.2.2.1.2.2 hh.2.2.1.2.1
    have hd := proper_orbit_half hh.2.2.2.1.2.2 hh.2.2.2.1.2.1
    omega

end SerreUniformitySiegelAndNonSplitCartan
