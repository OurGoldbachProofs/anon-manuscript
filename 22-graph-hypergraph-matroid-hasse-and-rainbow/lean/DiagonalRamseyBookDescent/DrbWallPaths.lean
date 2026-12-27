import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

abbrev WallProfile := ℝ → ℝ → ENNReal

def wallLine (a h d t : ℝ) : ℝ := h + d * (t - a)

def wallAdmissible (f : ℝ → ℝ) (p w μ A B : ℝ) : Prop :=
  0 < p ∧ p < 1 ∧ 0 < w ∧ 0 < μ ∧ μ < 1 ∧ 0 < A ∧ 0 < B ∧
  w * (-Real.log (1 - μ)) + (-Real.log p) / (1 - μ) < A ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → f t ≤ (A - δ) * t + (B - δ)

inductive WallPath (u : WallProfile) (θ h : ℝ) : ℝ → ℝ → Prop
  | start (pos : 0 < θ) (height : 0 < h) : WallPath u θ h θ h
  | step {a b H q d : ℝ} (previous : WallPath u θ h a H)
      (length : a < b) (density : 0 < q) (unit : q < 1)
      (slope : -Real.log (1 - q) < d)
      (calls : ∀ t ∈ Set.Icc a b, u q t < ENNReal.ofReal (wallLine a H d t)) :
      WallPath u θ h b (wallLine a H d b)

/-- The top endpoint is allowed to vary over the positive half-line.
All the calls for a target at most one are themselves at most one. -/
def wallFeasible (f : ℝ → ℝ) (u : WallProfile) (p s z : ℝ) : Prop :=
  0 < s ∧ 0 < z ∧
  ∃ w μ A B : ℝ,
    (wallAdmissible f p w μ A B ∧ A + s * B + w * s * (-Real.log μ) < (1+w) * z) ∨
    ∃ π θ h H : ℝ, π < p ∧ p < 1 ∧ wallAdmissible f π w μ A B ∧
      WallPath u θ h s H ∧ H < z ∧ A + s * B + w * θ * (-Real.log μ) < z + w * h

def wallCosts (f : ℝ → ℝ) (u : WallProfile) (p s : ℝ) : Set ENNReal :=
  {c | ∃ z, wallFeasible f u p s z ∧ c = ENNReal.ofReal z}

theorem wallPathLimits {u : WallProfile} {θ h s H : ℝ} (r : WallPath u θ h s H) :
    0 < θ ∧ θ ≤ s ∧ 0 < h := by
  induction r with
  | start hθ hh => exact ⟨hθ, le_rfl, hh⟩
  | step _ hab _ _ _ _ ih => exact ⟨ih.1, ih.2.1.trans hab.le, ih.2.2⟩

theorem wallPathMono {u v : WallProfile} {θ h s H : ℝ} (r : WallPath u θ h s H)
    (hvu : v ≤ u) : WallPath v θ h s H := by
  induction r with
  | start hθ hh => exact .start hθ hh
  | step _ hab hq hu hd hc ih =>
    exact .step ih hab hq hu hd fun t ht => (hvu _ _).trans_lt (hc t ht)

theorem wallFeasibleMono {f : ℝ → ℝ} {u v : WallProfile} {p s z : ℝ}
    (hvu : v ≤ u) (hz : wallFeasible f u p s z) : wallFeasible f v p s z := by
  obtain ⟨hs, hp, w, μ, A, B, hc⟩ := hz
  refine ⟨hs, hp, w, μ, A, B, ?_⟩
  rcases hc with hc | ⟨π, θ, h, H, hπ, hpp, adm, r, hH, hr⟩
  · exact Or.inl hc
  · exact Or.inr ⟨π, θ, h, H, hπ, hpp, adm, wallPathMono r hvu, hH, hr⟩

noncomputable def wallOperator (f : ℝ → ℝ) : WallProfile →o WallProfile where
  toFun u p s := sInf (wallCosts f u p s)
  monotone' := by
    intro u v huv p s
    apply sInf_le_sInf
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, wallFeasibleMono huv hz, rfl⟩

theorem wallOperatorBelow {f : ℝ → ℝ} {u : WallProfile} {p s : ℝ} {b : ENNReal} :
    wallOperator f u p s < b ↔
      ∃ z, wallFeasible f u p s z ∧ ENNReal.ofReal z < b := by
  change sInf (wallCosts f u p s) < b ↔ _
  rw [sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
    exact ⟨z, hz, h⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨_, ⟨z, hz, rfl⟩, h⟩

theorem wallOpenCalls {f : ℝ → ENNReal} (hf : UpperSemicontinuous f)
    {g : ℝ → ℝ} (hg : Continuous g) :
    IsOpen {t | f t < ENNReal.ofReal (g t)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨r, hxr, hr⟩ := exists_between (show f x < ENNReal.ofReal (g x) from hx)
  have hu := hf x r hxr
  have hl := (ENNReal.continuous_ofReal.comp hg).continuousAt.eventually (lt_mem_nhds hr)
  exact Filter.Eventually.mono (hu.and hl) fun _ h => h.1.trans h.2

theorem wallExtend {u : WallProfile} (hu : ∀ p, UpperSemicontinuous (u p))
    {θ h a b H q d : ℝ} (r : WallPath u θ h a H)
    (hab : a < b) (hq : 0 < q) (huq : q < 1) (hd : -Real.log (1 - q) < d)
    (hc : ∀ t ∈ Set.Icc a b, u q t < ENNReal.ofReal (wallLine a H d t)) :
    ∀ᶠ x in nhds b, WallPath u θ h x (wallLine a H d x) := by
  have ho := wallOpenCalls (hu q) (g := wallLine a H d) (by unfold wallLine; fun_prop)
  obtain ⟨l, v, ⟨hl, hv⟩, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds (hc b ⟨hab.le, le_rfl⟩))
  filter_upwards [lt_mem_nhds hab, gt_mem_nhds hv] with x hx hxv
  apply WallPath.step r hx hq huq hd
  intro t ht
  rcases le_or_gt t b with htb | htb
  · exact hc t ⟨ht.1, htb⟩
  · exact hsub (show t ∈ Set.Ioo l v from ⟨hl.trans htb, ht.2.trans_lt hxv⟩)

theorem wallFeasibleOpen {f : ℝ → ℝ} {u : WallProfile}
    (hu : ∀ p, UpperSemicontinuous (u p)) {p s z : ℝ}
    (hz : wallFeasible f u p s z) :
    ∀ᶠ x in nhds s, wallFeasible f u p x z := by
  obtain ⟨hs, hp, w, μ, A, B, hc⟩ := hz
  rcases hc with ⟨adm, h⟩ | ⟨π, θ, h, H, hπ, hpp, adm, r, hH, hr⟩
  · have hcont : Continuous (fun x : ℝ => A + x * B + w * x * (-Real.log μ)) := by fun_prop
    filter_upwards [lt_mem_nhds hs, hcont.continuousAt.eventually (gt_mem_nhds h)] with x hx ht
    exact ⟨hx, hp, w, μ, A, B, Or.inl ⟨adm, ht⟩⟩
  · cases r with
    | start hθ hh =>
      have hcont : Continuous (fun x : ℝ => A + x * B + w * x * (-Real.log μ)) := by fun_prop
      filter_upwards [lt_mem_nhds hθ, hcont.continuousAt.eventually (gt_mem_nhds hr)] with x hx ht
      exact ⟨hx, hp, w, μ, A, B, Or.inr ⟨π, x, h, h, hπ, hpp, adm, .start hx hh, hH, ht⟩⟩
    | @step a b V q d prev hab hq huq hd calls =>
      have hcont : Continuous (fun x : ℝ => A + x * B + w * θ * (-Real.log μ)) := by fun_prop
      have hline : Continuous (wallLine a V d) := by unfold wallLine; fun_prop
      filter_upwards [lt_mem_nhds hs, hcont.continuousAt.eventually (gt_mem_nhds hr),
        hline.continuousAt.eventually (gt_mem_nhds hH),
        wallExtend hu prev hab hq huq hd calls] with x hx ht hV hxPath
      exact ⟨hx, hp, w, μ, A, B, Or.inr ⟨π, θ, h, _, hπ, hpp, adm, hxPath, hV, ht⟩⟩

theorem wallSemicontinuous {f : ℝ → ℝ} {u : WallProfile}
    (hu : ∀ p, UpperSemicontinuous (u p)) (p : ℝ) :
    UpperSemicontinuous (wallOperator f u p) := by
  intro s b hs
  obtain ⟨z, hz, hzb⟩ := wallOperatorBelow.mp hs
  exact (wallFeasibleOpen hu hz).mono fun _ ht => wallOperatorBelow.mpr ⟨z, ht, hzb⟩

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.wallPathLimits
#print axioms DiagonalRamseyBookDescent.wallPathMono
#print axioms DiagonalRamseyBookDescent.wallFeasibleMono
#print axioms DiagonalRamseyBookDescent.wallOperatorBelow
#print axioms DiagonalRamseyBookDescent.wallOpenCalls
#print axioms DiagonalRamseyBookDescent.wallExtend
#print axioms DiagonalRamseyBookDescent.wallFeasibleOpen
#print axioms DiagonalRamseyBookDescent.wallSemicontinuous
