import TutteFlowBoundaryPotentialSystems.TfbBundles
import TutteFlowBoundaryPotentialSystems.TfbPotential

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb.Block

variable {V E : Type} [DecidableEq V] [Fintype E]
  {G : Network V E} {X : Finset V} {K : ℕ}

abbrev Z := ZMod 3

theorem flip (p q : V) (x : Z) : col (p,q) (-x) = col (q,p) x := by
  funext v
  simp only [col, Pi.sub_apply, point]
  split_ifs <;> abel

theorem along (s : V) (e : E) (h : e ∈ rim G {s}) (x : Z) (hx : x ≠ 0) :
    ∃ y : Z, y ≠ 0 ∧ col (edge G e) y = col (s,tip G s e) x := by
  rcases tip_spec h with ⟨a,b,_⟩ | ⟨a,b,_⟩
  · exact ⟨x,hx,by rw [edge,a,b]⟩
  · exact ⟨-x,neg_ne_zero.mpr hx,by rw [edge,a,b,flip]⟩

variable [Fintype V] [DecidableEq E]

def fixedAt (G : Network V E) (X : Finset V) (j : Obj G X) (b d : V → Z) : Prop :=
  (∀ v ∉ X, d v = 0) ∧ (∑ v, d v = 0) ∧
  ∀ s : ↥(low G X), d s = if j = .inr s then b s else 0

def response (G : Network V E) (X : Finset V) (j : Obj G X) (d : V → Z) (p q : V) : Prop :=
  ∀ t : Z, t ≠ 0 → ∃ f : E → Z, (∀ e ∈ bundle G X j, f e ≠ 0) ∧
    ∑ e ∈ bundle G X j, col (edge G e) (f e) = d + col (p,q) t

theorem assign_star (R : Region G X K) (b : V → Z) (s : ↥(low G X))
    (p q : ↥(high G X)) (hp : p ∈ pins R (.inr s)) (hq : q ∈ pins R (.inr s))
    (hn : p ≠ q) : ∃ d, fixedAt G X (.inr s) b d ∧ response G X (.inr s) d p q := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hq
  have ne : a.val ≠ c.val := fun e => hn (congrArg (nb R s) (Subtype.ext e))
  have ha := a.property
  have hc := c.property
  have hc' := Finset.mem_erase.mpr ⟨ne.symm,hc⟩
  have sz : (((rim G {s.val}).erase a.val).erase c.val).card = 2 := by
    rw [Finset.card_erase_of_mem hc',Finset.card_erase_of_mem ha]
    change deg G s - 1 - 1 = 2
    rw [(low_mem.mp s.property).2]
  obtain ⟨u,v,uv,h⟩ := Finset.card_eq_two.mp sz
  have hu := Finset.mem_erase.mp (show u ∈ ((rim G {s.val}).erase a.val).erase c.val by rw [h]; simp)
  have hv := Finset.mem_erase.mp (show v ∈ ((rim G {s.val}).erase a.val).erase c.val by rw [h]; simp)
  obtain ⟨ua,us⟩ := Finset.mem_erase.mp hu.2
  obtain ⟨va,vs⟩ := Finset.mem_erase.mp hv.2
  have uc := hu.1
  have vc := hv.1
  obtain ⟨x,y,nx,ny,eq⟩ := two_edges_cover (b s)
  let d := col (s.val,tip G s u) x + col (s.val,tip G s v) y
  have su := high_mem.mp (spoke R s.property us).2.1
  have sv := high_mem.mp (spoke R s.property vs).2.1
  refine ⟨d, ⟨?_,?_,?_⟩,?_⟩
  · intro w hw
    have := (low_mem.mp s.property).1
    simp only [d,col,Pi.add_apply,Pi.sub_apply,point]
    grind
  · simp [d, col, point, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  · intro r
    have hr := (low_mem.mp r.property).2
    have nu : tip G s u ≠ r.val := by grind
    have nv : tip G s v ≠ r.val := by grind
    by_cases hsr : s = r
    · subst r
      simp [d,col,point,nu,nv,eq]
    · have ns : s.val ≠ r.val := fun k => hsr (Subtype.ext k)
      simp [d,col,point,nu,nv,ns,hsr]
  · intro t nt
    obtain ⟨A,na,ea⟩ := along _ _ ha (-t) (neg_ne_zero.mpr nt)
    obtain ⟨C,nc,ec⟩ := along _ _ hc t nt
    obtain ⟨U,nu,eu⟩ := along _ _ us x nx
    obtain ⟨W,nw,ev⟩ := along _ _ vs y ny
    let f : E → Z := fun e => if e = a.val then A else if e = c.val then C else if e = u then U else W
    refine ⟨f,fun e _ => by unfold f; split_ifs <;> assumption,?_⟩
    change (∑ e ∈ rim G {s.val}, col (edge G e) (f e)) = d + col (tip G s a,tip G s c) t
    rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hc', h]
    simp only [Finset.sum_insert (show u ∉ ({v} : Finset E) from by simp [uv]),
      Finset.sum_singleton,f,ne.symm,ua,va,uc,vc,uv.symm,↓reduceIte,ea,ec,eu,ev,flip]
    unfold d col
    abel

theorem assign (R : Region G X K) (b : V → Z) (j : Obj G X)
    (p q : ↥(high G X)) (hp : p ∈ pins R j) (hq : q ∈ pins R j)
    (hn : p ≠ q) : ∃ d, fixedAt G X j b d ∧ response G X j d p q := by
  cases j with
  | inr s => exact assign_star R b s p q hp hq hn
  | inl e =>
    refine ⟨0,⟨by simp,by simp,by simp⟩,?_⟩
    intro t nt
    simp only [pins, Sum.elim_inl, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact (hn rfl).elim
    · exact ⟨fun _ => t,fun _ _ => nt,by simp [bundle,left,right,edge]⟩
    · exact ⟨fun _ => -t,fun _ _ => neg_ne_zero.mpr nt,by simp [bundle,left,right,edge,flip]⟩
    · exact (hn rfl).elim


theorem on_high (R : Region G X K) (b : V → Z) (bs : ∀ v ∉ X, b v = 0)
    (d : Obj G X → V → Z) (hd : ∀ j, fixedAt G X j b (d j)) :
    ∀ v ∉ high G X, (b - ∑ j, d j) v = 0 := by
  intro v hv
  simp only [Pi.sub_apply, Finset.sum_apply]
  by_cases h : v ∈ X
  · have := R.mind v h
    have hm : v ∈ low G X := low_mem.mpr ⟨h,by simp [high_mem,h] at hv; omega⟩
    let s : ↥(low G X) := ⟨v,hm⟩
    change b s - (∑ j, d j s) = 0
    simp only [fun j => (hd j).2.2 s]
    simp
  · simp [bs v h,fun j => (hd j).1 v h]

theorem raise_solution (R : Region G X K) (a c : Obj G X → ↥(high G X))
    (sel : ∀ j, a j ∈ pins R j ∧ c j ∈ pins R j ∧ a j ≠ c j)
    (hc : GroupConnected (Network.mk a c) Z) : Solid G X := by
  classical
  intro b bs bal
  choose d hd using fun j => assign R b j (a j) (c j) (sel j).1 (sel j).2.1 (sel j).2.2
  let r := b - ∑ j, d j
  have support : ∀ v ∉ high G X, r v = 0 := on_high R b bs d fun j => (hd j).1
  have total : ∑ v : ↥(high G X), r v = 0 := by
    rw [← Finset.sum_subtype (high G X) (fun _ => Iff.rfl) r,
      Finset.sum_subset (Finset.subset_univ _) (fun v _ h => support v h)]
    simp only [r, Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib]
    rw [bal,Finset.sum_comm]
    simp [fun j => (hd j).1.2.1]
  obtain ⟨t,nt,eq⟩ := hc (fun v => r v) total
  choose f hf using fun j => (hd j).2 (t j) (nt j)
  have net : ∑ j, col ((a j).val,(c j).val) (t j) = r := by
    funext v
    by_cases hv : v ∈ high G X
    · have he := congrFun eq ⟨v,hv⟩
      rw [boundary_apply] at he
      simpa only [col,point,Finset.sum_apply,Pi.sub_apply,Subtype.ext_iff] using he
    · have hn (w : ↥(high G X)) : w.val ≠ v := by rintro rfl; exact hv w.property
      simp [col,point,Finset.sum_apply,hn,support v hv]
  let g (e : E) : Z := if h : e ∈ spanEdges G X then f ((covered R).mp h).choose e else 0
  have fg (j : Obj G X) (e : E) (he : e ∈ bundle G X j) : g e = f j e := by
    have h := (covered R).mpr ⟨j,he⟩
    unfold g
    rw [dite_eq_left h, no_overlap R ((covered R).mp h).choose_spec he]
  refine ⟨g,?_,?_⟩
  · intro e he
    obtain ⟨j,hj⟩ := (covered R).mp he
    rw [fg j e hj]
    exact (hf j).1 e hj
  · rw [bundle_sum R]
    calc
      _ = ∑ j, (d j + col ((a j).val,(c j).val) (t j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← (hf j).2]
        exact Finset.sum_congr rfl fun e he => by rw [fg j e he]
      _ = b := by rw [Finset.sum_add_distrib,net]; unfold r; abel


end Tfb.Block
