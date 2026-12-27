import ListEdgeColoringPfaffianAndBurnsideSystems.LecGalKonig
import ListEdgeColoringPfaffianAndBurnsideSystems.LecGalStable
import ListEdgeColoringPfaffianAndBurnsideSystems.LecOffline

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Galvin

variable {E A B : Type} {L : E → A} {R : E → B} {s : Finset E} {c : E → ℕ}

variable {k : ℕ} {x y z : E}

theorem ProperOn.inject_out (hp : ProperOn L R s c)
    (hy : y ∈ out (Better L R c) s x) (hz : z ∈ out (Better L R c) s x)
    (eq : c y = c z) : y = z := by
  obtain ⟨hys, hy'⟩ := mem_out.mp hy
  obtain ⟨hzs, hz'⟩ := mem_out.mp hz
  apply hp.eq_of_color hys hzs _ eq
  rcases hy' with ⟨hyL, hylt⟩ | ⟨hyR, hygt⟩ <;>
    rcases hz' with ⟨hzL, hzlt⟩ | ⟨hzR, hzgt⟩
  · exact .inl (hyL.symm.trans hzL)
  · omega
  · omega
  exact .inr (hyR.symm.trans hzR)

theorem ProperOn.out_lt (hp : ProperOn L R s c) (hc : ∀ e ∈ s, c e < k) (hx : x ∈ s) :
    (out (Better L R c) s x).card < k := by
  have hxk := hc x hx
  have lt : ((Finset.range k).erase (c x)).card < k := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hxk), Finset.card_range]
    omega
  refine lt_of_le_of_lt (Finset.card_le_card_of_injOn c ?_ (fun _ hy _ hz => hp.inject_out hy hz)) lt
  intro y hy
  obtain ⟨hys, hy'⟩ := mem_out.mp hy
  exact Finset.mem_erase.mpr ⟨hy'.elim (fun h => h.2.ne) (fun h => h.2.ne'),
    Finset.mem_range.mpr (hc y hys)⟩

variable [DecidableEq E]

theorem galvin_win (h : degree L R s ≤ k) : Win (Line L R) s (fun _ => k) := by
  obtain ⟨c, hp, hc⟩ := konig h
  exact kernel_win hp.perfect (fun _ hx => hp.out_lt hc hx)

variable [Fintype E]

def EdgePaintable (L : E → A) (R : E → B) (f : E → ℕ) : Prop :=
  Paintable (Line L R) f

theorem galvin_online (L : E → A) (R : E → B) :
    EdgePaintable L R (fun _ => degree L R Finset.univ) :=
  galvin_win le_rfl

omit [DecidableEq E] in
theorem degree_bound {d : E → Fin k}
    (h : ∀ x y, Line L R x y → d x ≠ d y) :
    degree L R Finset.univ ≤ k := by
  have hp : ProperOn L R Finset.univ (fun e => (d e).val) :=
    fun x _ y _ adj eq => h x y adj (Fin.ext eq)
  exact hp.degree_le (fun x _ => (d x).isLt)

theorem galvin_iff : EdgePaintable L R (fun _ => k) ↔ degree L R Finset.univ ≤ k := by
  constructor
  · intro h
    obtain ⟨_, hc⟩ := Paintable.color h
    exact degree_bound hc
  exact galvin_win

/-- All three notions give the same threshold, including the graph with no edges. -/
theorem galvin_thresholds :
    (EdgePaintable L R (fun _ => k) ↔ degree L R Finset.univ ≤ k) ∧
    (Choosable (Line L R) (fun _ => k) ↔ degree L R Finset.univ ≤ k) ∧
    ((∃ d : E → Fin k, ∀ x y, Line L R x y → d x ≠ d y) ↔ degree L R Finset.univ ≤ k) := by
  refine ⟨galvin_iff, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨_, hc⟩ := Choosable.color (@h)
    exact degree_bound hc
  · intro h
    exact Paintable.choosable (galvin_iff.mpr h)
  · exact fun ⟨_, hd⟩ => degree_bound hd
  exact fun h => Paintable.color (galvin_iff.mpr h)

end Lec.Galvin
