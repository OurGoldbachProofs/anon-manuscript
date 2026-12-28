module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseSize
public import ErdosStrausSierpinskiAndEgyptianSystems.EseScaling

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

theorem evenFour {n : ℕ} (hn : 3 ≤ n) (h : 2 ∣ n) : Strict 4 n := by
  obtain ⟨t,rfl⟩ := h
  have ht : 2 ≤ t := by omega
  exact ⟨t,t+1,t*(t+1),⟨by omega,by omega,by positivity,by ring⟩,by omega,
    by nlinarith only [ht]⟩

theorem oddThree {n : ℕ} (h : n % 4 = 3) : Strict 4 n := by
  obtain ⟨t,ht⟩ : 4 ∣ n+1 := by omega
  have hp : 0 < t := by omega
  have hn : 3 ≤ n := by omega
  have l : t < n*t := by nlinarith only [hp,hn]
  refine ⟨t,n*t+1,n*t*(n*t+1),⟨hp,by positivity,by positivity,?_⟩,
    by omega,by nlinarith only [show 2 ≤ n*t by omega]⟩
  nlinarith only [congrArg (fun u => u*(n*t)*(n*t+1)^2) ht]

end Ese
