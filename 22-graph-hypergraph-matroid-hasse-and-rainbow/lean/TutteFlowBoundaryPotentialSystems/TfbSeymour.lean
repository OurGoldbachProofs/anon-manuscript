import TutteFlowBoundaryPotentialSystems.TfbThreeTrees
import TutteFlowBoundaryPotentialSystems.TfbTwoTrees
import TutteFlowBoundaryPotentialSystems.TfbContraction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

namespace Six

variable {V E : Type}

def copies (G : Network V E) (n : ℕ) : Network V (E × Fin n) :=
  ⟨G.src ∘ Prod.fst, G.tgt ∘ Prod.fst⟩

theorem doubled [Fintype E] (G : Network V E) (h : EdgeConnected G 3) :
    EdgeConnected (copies G 2) 6 := by
  intro s hs ht
  have eq : cut (copies G 2) s = 2 * cut G s := by
    simp only [cut, copies, Function.comp_apply, Fintype.sum_prod_type, Finset.mul_sum,
      Fin.sum_univ_two, two_mul]
    rfl
  rw [eq]
  have := h s hs ht
  omega

variable [DecidableEq V]

theorem copy_net [Fintype E] {C : Type} [AddCommGroup C] (G : Network V E) (n : ℕ)
    (f : E × Fin n → C) :
    boundary (copies G n) f = boundary G (fun e => ∑ i, f (e,i)) := by
  funext v
  rw [boundary_apply, boundary_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : G.src e = v <;> by_cases k : G.tgt e = v <;>
    simp [copies, h, k]

noncomputable def splitFour (f : E × Fin 2 → ℝ) (p : E × Fin 4) :=
  (f (p.1,0) + f (p.1,1) + 2) / 4

theorem split_net [Fintype E] (G : Network V E) (f : E × Fin 2 → ℝ) (v : V) :
    boundary (copies G 4) (splitFour f) v = boundary (copies G 2) f v +
      2 * ((boundary G (Rounding.ones E) v : ℤ) : ℝ) := by
  have cast : boundary G (fun _ => (1 : ℝ)) v = ((boundary G (Rounding.ones E) v : ℤ) : ℝ) := by
    simpa [Rounding.ones] using
      boundary_map G (Rounding.ones E) (Int.castRingHom ℝ).toAddMonoidHom v
  rw [← cast, copy_net, copy_net, boundary_apply, boundary_apply, boundary_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [splitFour, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fin.sum_univ_two]
  split_ifs <;> ring

theorem split_bound [Fintype E] (f : E × Fin 2 → ℝ)
    (bound : ∀ e, |f e| ≤ 1 + 1 / ((Fintype.card (E × Fin 2) : ℝ) + 1)) :
    ∃ δ : ℝ, 0 ≤ δ ∧ (Fintype.card (E × Fin 4) : ℝ) * δ < 1 ∧
      ∀ p, -δ ≤ splitFour f p ∧ splitFour f p ≤ 1 + δ := by
  let a : ℝ := 1 / ((Fintype.card (E × Fin 2) : ℝ) + 1)
  refine ⟨a / 2, by unfold a; positivity, ?_, ?_⟩
  · unfold a
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    push_cast
    have pos : 0 < (Fintype.card E : ℝ) * 2 + 1 := by positivity
    field_simp
    linarith
  · intro p
    have b₀ : |f (p.1,0)| ≤ 1 + a := bound _
    have b₁ : |f (p.1,1)| ≤ 1 + a := bound _
    obtain ⟨l₀,h₀⟩ := abs_le.mp b₀
    obtain ⟨l₁,h₁⟩ := abs_le.mp b₁
    unfold splitFour
    constructor <;> linarith

theorem sum_bits (g : E × Fin 4 → ℤ) (h : Rounding.Bits g) (e : E) :
    (((1 + ∑ i, g (e,i) : ℤ) : ZMod 6)) ≠ 0 := by
  have lo : 0 ≤ ∑ i, g (e,i) :=
    Finset.sum_nonneg fun i _ => by rcases h (e,i) with hi | hi <;> omega
  have hi : ∑ i, g (e,i) ≤ 4 := by
    have hle := Finset.sum_le_card_nsmul Finset.univ (fun i => g (e,i)) 1
      (by intro i _; rcases h (e,i) with hi | hi <;> omega)
    simpa using hle
  intro eq
  have := Int.le_of_dvd (by omega : 0 < 1 + ∑ i, g (e,i))
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp eq)
  omega

end Six

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- Double every edge to pack three trees. The real lift on each pair has
magnitude at most two plus a small slack. Translating by three and rounding
four equal bits gives an integer representative in the range one to five. -/
theorem three_edge_six_group (G : Network V E) (hc : EdgeConnected G 3) :
    GroupConnected G (ZMod 6) := by
  classical
  intro β bal
  rcases isEmpty_or_nonempty V with empty | ne
  · exact ⟨0, fun e => empty.elim (G.src e), funext fun v => empty.elim v⟩
  obtain ⟨r⟩ := ne
  have : Nonempty V := ⟨r⟩
  let H := Six.copies G 2
  have pack : TreePack H.src H.tgt 3 :=
    (nash_williams_tutte H.src H.tgt 3).mp (even_edge_partition H 3 (Six.doubled G hc))
  obtain ⟨T,inj,nonsing⟩ := Rounding.tree_rows H r 3 pack
  let d := boundary G (Rounding.ones E)
  let b := fun v : {v // v ≠ r} => ((β v).val : ℤ) - 3 * d v
  obtain ⟨f,z,hf,eq⟩ := small_lift _ T inj nonsing (Rounding.reduced_int H r) b
  obtain ⟨δ,hδ,small,bound⟩ := Six.split_bound f hf
  let u := fun v : {v // v ≠ r} => ((β v).val : ℤ) - d v + 6 * z v
  have net (v : {v // v ≠ r}) : boundary (Six.copies G 4) (Six.splitFour f) v = (u v : ℝ) := by
    have row : boundary (Six.copies G 2) f v = (b v : ℝ) + 6 * (z v : ℝ) :=
      (Rounding.reduced_net H r f v).symm.trans (congrFun eq v)
    rw [Six.split_net, row]
    unfold u b d
    push_cast
    ring
  obtain ⟨y,hy,rest⟩ := Rounding.integer_root _ r _ u net
  obtain ⟨g,bit,bg⟩ := Rounding.exact_bits _ y _ δ hδ small bound hy
  rw [Six.copy_net] at bg
  let m := Rounding.ones E + fun e => ∑ i, g (e,i)
  refine ⟨fun e => (m e : ZMod 6),Six.sum_bits g bit,?_⟩
  apply Rounding.root_eq _ _ r (boundary_total _ _) bal
  intro v hv
  have cast : boundary G (fun e => (m e : ZMod 6)) v = ((boundary G m v : ℤ) : ZMod 6) :=
    boundary_map G m (Int.castRingHom (ZMod 6)).toAddMonoidHom v
  rw [cast]
  unfold m
  rw [boundary_add, bg, Pi.add_apply, show y v = u ⟨v,hv⟩ from rest ⟨v,hv⟩]
  simp [u,d,show (6 : ZMod 6) = 0 by decide]

namespace Six

section Repair

variable {W J C : Type} [DecidableEq W] [Fintype J] [AddCommGroup C]

theorem cut_sum (G : Network W J) (X : Finset W) (f : J → C) :
    ∑ v ∈ X, boundary G f v = ∑ e ∈ rim G X, if G.src e ∈ X then f e else -f e := by
  simp only [boundary_apply]
  rw [Finset.sum_comm,rim,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq]
  by_cases a : G.src e ∈ X <;> by_cases b : G.tgt e ∈ X <;> simp [a,b]

theorem small_rim [Fintype W] [DecidableEq J] (G : Network W J) (bridge : Bridgeless G)
    (h : ¬ EdgeConnected G 3) :
    ∃ X : Finset W, X.Nonempty ∧ Xᶜ.Nonempty ∧
      (rim G X = ∅ ∨ ∃ e j, e ≠ j ∧ rim G X = {e,j}) := by
  classical
  unfold EdgeConnected at h
  push Not at h
  obtain ⟨s,⟨x,hx⟩,⟨y,hy⟩,hs⟩ := h
  let X := Finset.univ.filter fun v => s v = true
  have size : cut G s = (rim G X).card := by
    unfold cut rim
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro e _
    cases h₁ : s (G.src e) <;> cases h₂ : s (G.tgt e) <;> simp [X,h₁,h₂]
  refine ⟨X,⟨x,by simp [X,hx]⟩,⟨y,by simp [X,hy]⟩,?_⟩
  have := bridge s
  rcases show (rim G X).card = 0 ∨ (rim G X).card = 2 by omega with hz | ht
  · exact Or.inl (Finset.card_eq_zero.mp hz)
  · exact Or.inr (Finset.card_eq_two.mp ht)

theorem secure_other (G : Network W J) (a b : W)
    (h : HasFlow (folded G (foldTo {a,b} a)) C) :
    ∃ f : J → C, (∀ e, f e ≠ 0) ∧ ∀ v, v ≠ a → v ≠ b → boundary G f v = 0 := by
  obtain ⟨f,nz,eq⟩ := h
  refine ⟨f,nz,?_⟩
  intro v va vb
  have hmem : a ∈ ({a,b} : Finset W) := by simp
  have hnot : v ∉ ({a,b} : Finset W) := by simp [va,vb]
  have hv := congrFun eq (foldTo {a,b} a v)
  simp only [boundary_apply,folded,Function.comp_apply,fold_single hmem hnot,
    Pi.zero_apply] at hv
  rw [boundary_apply]
  exact hv

theorem empty_repair [Fintype W] (G : Network W J) (X : Finset W) (empty : rim G X = ∅)
    (a b : W) (ha : a ∈ X) (hb : b ∉ X)
    (h : HasFlow (folded G (foldTo {a,b} a)) C) : HasFlow G C := by
  obtain ⟨f,nz,off⟩ := secure_other G a b h
  have zero := cut_sum G X f
  rw [empty, Finset.sum_empty, Finset.sum_eq_single_of_mem a ha
    (fun i hi ne => off i ne (fun e => hb (e ▸ hi)))] at zero
  refine ⟨f,nz,Rounding.root_eq _ _ b (boundary_total G f) (by simp) ?_⟩
  intro x xb
  by_cases xa : x = a
  · subst x
    exact zero
  exact off x xa xb

theorem two_repair [Fintype W] [DecidableEq J] (G : Network W J) (X : Finset W)
    (e j : J) (ne : e ≠ j) (cut : rim G X = {e,j})
    (h : HasFlow (folded G (foldTo {G.src e,G.tgt e} (G.src e))) C) : HasFlow G C := by
  obtain ⟨f,nz,off⟩ := secure_other G (G.src e) (G.tgt e) h
  let c := -boundary G f (G.src e)
  let d : J → C := fun i => if i = e then c else 0
  have bd : boundary G d = col (edge G e) c := by
    funext v
    rw [boundary_apply, Fintype.sum_eq_single e]
    · simp [d,col,point,edge]
    · intro i hi
      simp [d,hi]
  have net : boundary G (f+d) = 0 := by
    apply Rounding.root_eq _ _ (G.tgt e) (boundary_total G _) (by simp)
    intro v vt
    rw [boundary_add,bd,Pi.add_apply]
    by_cases vs : v = G.src e
    · subst v
      simp [col,edge,point,Ne.symm vt,c]
    simp [col,edge,point,Ne.symm vt,Ne.symm vs,off v vs vt]
  have he : (f + d) e ≠ 0 := by
    intro zero
    have eq := cut_sum G X (f+d)
    rw [cut,Finset.sum_pair ne,net,zero] at eq
    by_cases m : G.src j ∈ X <;> simp [m,d,Ne.symm ne,Ne.symm (nz j)] at eq
    exact nz j eq
  refine ⟨f+d,?_,net⟩
  intro i
  by_cases ie : i = e
  · subst i
    exact he
  simpa [d,ie] using nz i

end Repair

end Six

/-- A bridge-free graph reduces to the three-edge-connected case for
existence of a nowhere-zero flow. Empty cuts and two-cuts require different
repairs. The contracted edge is kept as a loop during the recursion. -/
theorem reduce_to_three {C : Type} [AddCommGroup C]
    (base : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : Network W E),
      EdgeConnected H 3 → HasFlow H C)
    (G : Network V E) (bridge : Bridgeless G) : HasFlow G C := by
  classical
  suffices go : ∀ m : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (H : Network W E),
      Fintype.card W = m → Bridgeless H → HasFlow H C from go _ G rfl bridge
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro W _ _ H hw hb
    by_cases hc : EdgeConnected H 3
    · exact base H hc
    have shrink (a b : W) (ne : a ≠ b) :
        HasFlow (folded H (foldTo {a,b} a)) C := by
      have small : Fintype.card (Kept {a,b} a) < m := by
        rw [← hw]
        exact fold_smaller a (by simp [ne])
      exact ih _ small _ rfl (fun s => hb (s ∘ foldTo {a,b} a))
    obtain ⟨X,⟨a,ha⟩,⟨b,hb'⟩,cases⟩ := Six.small_rim H hb hc
    rcases cases with empty | ⟨e,j,ne,cut⟩
    · have outside := Finset.mem_compl.mp hb'
      exact Six.empty_repair H X empty a b ha outside
        (shrink a b (fun eq => outside (eq ▸ ha)))
    · have mem : e ∈ rim H X := by rw [cut]; simp
      have diff : H.src e ≠ H.tgt e := by
        intro eq
        exact (Finset.mem_filter.mp mem).2 (by rw [eq])
      exact Six.two_repair H X e j ne cut (shrink _ _ diff)

/-- Seymour's six-flow theorem for finite multigraphs, including disconnected
graphs with loops and arbitrary parallel multiplicities. -/
theorem seymour_six_flow (G : Network V E) (bridge : Bridgeless G) : IntegerFlow G 6 :=
  (cyclic_integer_iff G).mp (reduce_to_three
    (fun H hc => connected_flow H (three_edge_six_group H hc)) G bridge)

end Tfb
