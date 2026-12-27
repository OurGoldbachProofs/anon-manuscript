import PosetBalanceOneThird.PboPrefixes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird

noncomputable section

variable {α : Type*} [PartialOrder α]

def upwards (s : Finset α) : Prop := ∀ a ∈ s, ∀ b : α, a < b → b ∈ s

variable [DecidableEq α] {a b c : Finset α} {x : α}

theorem up_inter (ha : upwards a) (hb : upwards b) : upwards (a ∩ b) := by
  intro v hv w h
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hv
  exact Finset.mem_inter.mpr ⟨ha v h₁ w h,hb v h₂ w h⟩

theorem up_erase (ha : upwards a) (hx : x ∈ starts a) : upwards (a.erase x) := by
  intro v hv w h
  have hm := Finset.mem_of_mem_erase hv
  exact Finset.mem_erase.mpr
    ⟨fun e => (starts_mem.mp hx).2 v hm (e ▸ h),ha v hm w h⟩

def lead (a : Finset α) (x : α) : ℕ := if x ∈ starts a then ways (a.erase x) else 0

theorem sum_lead (ha : a.Nonempty) (hs : a ⊆ b) : ∑ v ∈ b, lead a v = ways a := by
  rw [ways_sum ha,← Finset.sum_subset ((starts_sub a).trans hs)
    (f := lead a) (by intro v _ hv; simp [lead,hv])]
  exact Finset.sum_congr rfl fun v hv => ite_eq_left hv

theorem cut_lead_bound (ha : upwards a) (hc : upwards c) (hs : c ⊆ a) (hm : x ∈ c)
    (ih : ∀ p q, upwards p → upwards q → p ∪ q ⊆ a →
      ways p * ways q ≤ ways (p ∩ q) * ways (p ∪ q)) :
    lead a x * ways c ≤ lead c x * ways a := by
  by_cases hx : x ∈ starts a
  · have hy : x ∈ starts c :=
      starts_mem.mpr ⟨hm,fun v hv => (starts_mem.mp hx).2 v (hs hv)⟩
    have e : a.erase x ∪ c = a := by
      ext v
      simp only [Finset.mem_union,Finset.mem_erase]
      have hsub : v ∈ c → v ∈ a := fun h => hs h
      grind
    have h := ih _ _ (up_erase ha hx) hc (by rw [e])
    rw [Finset.erase_inter,Finset.inter_eq_right.mpr hs,e] at h
    simpa only [lead,hx,hy,↓reduceIte] using h
  simp [lead,hx]

theorem exclusive_bound (ha : upwards a) (hb : upwards b) (hm : x ∉ b)
    (ih : ∀ p q, upwards p → upwards q → p ∪ q ⊂ a ∪ b →
      ways p * ways q ≤ ways (p ∩ q) * ways (p ∪ q)) :
    lead a x * ways b ≤ ways (a ∩ b) * lead (a ∪ b) x := by
  by_cases hx : x ∈ starts a
  · have mx := starts_sub a hx
    have hu : x ∈ starts (a ∪ b) := by
      refine starts_mem.mpr ⟨Finset.mem_union_left _ mx,?_⟩
      intro v hv h
      rcases Finset.mem_union.mp hv with h'|h'
      · exact (starts_mem.mp hx).2 v h' h
      exact hm (hb v h' x h)
    have he : a.erase x ∪ b = (a ∪ b).erase x := by
      rw [Finset.erase_union_distrib,Finset.erase_eq_of_notMem hm]
    have e := ih _ _ (up_erase ha hx) hb (by
      rw [he]; exact Finset.erase_ssubset (starts_sub _ hu))
    rw [Finset.erase_inter,Finset.erase_eq_of_notMem
      (show x ∉ a ∩ b from fun h => hm (Finset.mem_inter.mp h).2),he] at e
    simpa only [lead,hx,hu,↓reduceIte] using e
  simp [lead,hx]

theorem shared_bound (ha : upwards a) (hb : upwards b) (hm : x ∈ a ∩ b)
    (ih : ∀ p q, upwards p → upwards q → p ∪ q ⊂ a ∪ b →
      ways p * ways q ≤ ways (p ∩ q) * ways (p ∪ q)) :
    lead a x * lead b x ≤ lead (a ∩ b) x * lead (a ∪ b) x := by
  by_cases hx : x ∈ starts a
  case neg => simp [lead,hx]
  by_cases hy : x ∈ starts b
  case neg => simp [lead,hy]
  have hu : x ∈ starts (a ∪ b) := by
    refine starts_mem.mpr ⟨Finset.mem_union_left _ (starts_sub _ hx),?_⟩
    intro v hv
    rcases Finset.mem_union.mp hv with hv|hv
    · exact (starts_mem.mp hx).2 v hv
    exact (starts_mem.mp hy).2 v hv
  have hc : x ∈ starts (a ∩ b) := starts_mem.mpr
    ⟨hm,fun v hv => (starts_mem.mp hx).2 v (Finset.mem_inter.mp hv).1⟩
  have h := ih _ _ (up_erase ha hx) (up_erase hb hy) (by
    rw [← Finset.erase_union_distrib]; exact Finset.erase_ssubset (starts_sub _ hu))
  rw [show a.erase x ∩ b.erase x = (a ∩ b).erase x by
    ext v; simp only [Finset.mem_inter, Finset.mem_erase]; tauto,
    ← Finset.erase_union_distrib] at h
  simpa only [lead,hx,hy,hc,hu,↓reduceIte] using h

theorem local_numeric (a b c x y z u : ℕ)
    (hx : x*c ≤ z*a) (hy : y*c ≤ z*b) (hu : x*y ≤ z*u) :
    (x*b + a*y)*c ≤ c*u*c + a*b*z := by
  by_cases hz : z = 0
  · subst z
    simp at hx hy
    rcases hx with hx|hc
    · rcases hy with rfl|rfl <;> simp [hx]
    simp [hc]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
  have h : x*c*(z*b) + y*c*(z*a) ≤ z*a*(z*b) + x*c*(y*c) := by
    have h₁ := Nat.mul_le_mul_left (z*a-x*c) hy
    rw [Nat.sub_mul,Nat.sub_mul] at h₁
    have h₂ := Nat.mul_le_mul_right (z*b) hx
    have h₃ := Nat.mul_le_mul_right (y*c) hx
    rw [mul_comm (y*c) (z*a)]
    omega
  nlinarith only [h,Nat.mul_le_mul_right (c*c) hu]

/-- Log-supermodularity of extension counts on the lattice of filters,
by simultaneous deletion at a common minimal letter. -/
theorem filters_product (ha : upwards a) (hb : upwards b) :
    ways a * ways b ≤ ways (a ∩ b) * ways (a ∪ b) := by
  suffices h : ∀ s : Finset α, ∀ p q, upwards p → upwards q → p ∪ q = s →
      ways p * ways q ≤ ways (p ∩ q) * ways (p ∪ q) from h _ a b ha hb rfl
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rintro p q hp hq rfl
    by_cases he : p ⊆ q
    · rw [Finset.union_eq_right.mpr he,Finset.inter_eq_left.mpr he]
    by_cases hg : q ⊆ p
    · rw [Finset.union_eq_left.mpr hg,Finset.inter_eq_right.mpr hg,mul_comm]
    have hn : p.Nonempty := by
      by_contra h; exact he (by rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp)
    have hm : q.Nonempty := by
      by_contra h; exact hg (by rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp)
    have hr : (p ∪ q).Nonempty := hn.mono Finset.subset_union_left
    have hsmall (d f : Finset α) (hd : upwards d) (hf : upwards f) (hl : d ∪ f ⊂ p ∪ q) :=
      ih _ hl d f hd hf rfl
    have stepI (v : α) (hv : v ∈ p ∪ q) :
        (lead p v * ways q + ways p * lead q v) * ways (p ∩ q) ≤
        ways (p ∩ q) * lead (p ∪ q) v * ways (p ∩ q) + ways p * ways q * lead (p ∩ q) v := by
      by_cases hc : v ∈ p ∩ q
      · have lp : p ⊂ p ∪ q := ⟨Finset.subset_union_left,
          fun h => hg (Finset.subset_union_right.trans h)⟩
        have lq : q ⊂ p ∪ q := ⟨Finset.subset_union_right,
          fun h => he (Finset.subset_union_left.trans h)⟩
        exact local_numeric _ _ _ _ _ _ _
          (cut_lead_bound hp (up_inter hp hq) Finset.inter_subset_left hc
            (fun _ _ h₁ h₂ h => hsmall _ _ h₁ h₂ (Finset.ssubset_of_subset_of_ssubset h lp)))
          (cut_lead_bound hq (up_inter hp hq) Finset.inter_subset_right hc
            (fun _ _ h₁ h₂ h => hsmall _ _ h₁ h₂ (Finset.ssubset_of_subset_of_ssubset h lq)))
          (shared_bound hp hq hc hsmall)
      have hz : lead (p ∩ q) v = 0 := ite_eq_right (fun h => hc (starts_sub _ h))
      rcases Finset.mem_union.mp hv with h|h
      · have ho : v ∉ q := fun g => hc (Finset.mem_inter.mpr ⟨h,g⟩)
        have h0 : lead q v = 0 := ite_eq_right (fun h => ho (starts_sub _ h))
        rw [h0,hz,mul_zero,add_zero,mul_zero,add_zero]
        exact Nat.mul_le_mul_right _ (exclusive_bound hp hq ho hsmall)
      have ho : v ∉ p := fun g => hc (Finset.mem_inter.mpr ⟨g,h⟩)
      have h0 : lead p v = 0 := ite_eq_right (fun h => ho (starts_sub _ h))
      rw [h0,hz,zero_mul,zero_add,mul_zero,add_zero,mul_comm (ways p) (lead q v)]
      have hb' := exclusive_bound hq hp ho (by rw [Finset.union_comm q p]; exact hsmall)
      rw [Finset.inter_comm,Finset.union_comm] at hb'
      exact Nat.mul_le_mul_right _ hb'
    have h := Finset.sum_le_sum stepI
    simp only [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum] at h
    rw [sum_lead hn Finset.subset_union_left,sum_lead hm Finset.subset_union_right,
      sum_lead hr (Finset.Subset.refl _)] at h
    have lh : ∑ v ∈ p ∪ q, lead (p ∩ q) v ≤ ways (p ∩ q) := by
      rcases (p ∩ q).eq_empty_or_nonempty with e|e
      · rw [e]
        simp [lead,starts]
      exact (sum_lead e (Finset.inter_subset_left.trans Finset.subset_union_left)).le
    apply Nat.le_of_mul_le_mul_right _ (show 0 < ways (p ∩ q) from orders_pos _)
    nlinarith only [h,Nat.mul_le_mul_left (ways p * ways q) lh]

end
end PosetBalanceOneThird
