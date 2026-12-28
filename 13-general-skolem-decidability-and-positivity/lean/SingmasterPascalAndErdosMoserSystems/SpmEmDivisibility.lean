module

public import SingmasterPascalAndErdosMoserSystems.SpmEmSieve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

theorem Solution.four {m k : ℕ} (h : Solution m k) (hm : 3 < m) : 4 ∣ k := by
  have he := even_iff_two_dvd.mp (h.even hm)
  have h5 := h.exclude hm (p := 5) (by norm_num) (by decide) (r := 2) (by decide) (by decide)
  omega

theorem Solution.twelve {m k : ℕ} (h : Solution m k) (hm : 3 < m) : 12 ∣ k := by
  have hf := h.four hm
  have h7 : Nat.Prime 7 := by norm_num
  have h2 := h.exclude hm h7 (by decide) (r := 2) (by decide) (by decide)
  have h4 := h.exclude hm h7 (by decide) (r := 4) (by decide) (by decide)
  omega

theorem Solution.sixty {m k : ℕ} (h : Solution m k) (hm : 3 < m) : 60 ∣ k := by
  have ht := h.twelve hm
  have h11 : Nat.Prime 11 := by norm_num
  have h31 : Nat.Prime 31 := by norm_num
  have h2 := h.exclude hm h11 (by decide) (r := 2) (by decide) (by decide)
  have h6 := h.exclude hm h31 (by decide) (r := 6) (by decide) (by decide +kernel)
  have h18 := h.exclude hm h31 (by decide) (r := 18) (by decide) (by decide +kernel)
  have h24 := h.exclude hm h31 (by decide) (r := 24) (by decide) (by decide +kernel)
  omega

theorem Solution.one_twenty {m k : ℕ} (h : Solution m k) (hm : 3 < m) : 120 ∣ k := by
  have ht := h.sixty hm
  have h17 : Nat.Prime 17 := by norm_num
  have h4 := h.exclude hm h17 (by decide) (r := 4) (by decide) (by decide)
  have h12 := h.exclude hm h17 (by decide) (r := 12) (by decide) (by decide)
  omega

end Spm.Em
