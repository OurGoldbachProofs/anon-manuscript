import GracefulTreeLabelingAndDecompositions.GtlRootPeel
import GracefulTreeLabelingAndDecompositions.GtlTransfer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

variable {H : SimpleGraph V} {a b : V} {S : V → Prop}

def Run (k n d : ℕ) : Prop := k ≤ d ∧ d ≤ k+n

theorem type_one_transfer (h : IsGraceful G m f) (s : Shift G H a b S)
    {u n : ℕ} (sum : f a + f b = u+(u+n))
    (span : ∀ d, Run u n d ↔ ∃ x, S x ∧ f x = d) : IsGraceful H m f := by
  apply transfer h s
  intro x p
  have := (span (f x)).mpr ⟨x,p,rfl⟩
  unfold Run at this
  obtain ⟨y,q,e⟩ := (span (u+(u+n)-f x)).mp (by unfold Run; omega)
  exact ⟨y,q,by omega⟩

theorem type_two_transfer (h : IsGraceful G m f) (s : Shift G H a b S)
    {u v n : ℕ} (sum : f a + f b = u+(v+n))
    (span : ∀ d, Run u n d ∨ Run v n d ↔ ∃ x, S x ∧ f x = d) : IsGraceful H m f := by
  apply transfer h s
  intro x p
  have := (span (f x)).mpr ⟨x,p,rfl⟩
  unfold Run at this
  obtain ⟨y,q,e⟩ := (span (u+(v+n)-f x)).mp (by unfold Run; omega)
  exact ⟨y,q,by omega⟩

theorem transfer_root (h : IsGraceful G m f) (s : Shift G H a b S)
    (p : Balanced f a b S) {r : V} (z : f r = k) :
    ∃ g, IsGraceful H m g ∧ g r = k ∧ ∀ x, S x → H.Adj b x ∧ ¬H.Adj a x :=
  ⟨f,transfer h s p,z,fun _ t => ⟨shift_adj s t,shift_deleted s t⟩⟩

end GracefulTreeLabelingAndDecompositions

namespace GracefulTreeLabelingAndDecompositions

def strips (l h p : ℕ) := Finset.Ico l (l+p) ∪ Finset.Ico (h-p) h

theorem strips_card {l h p : ℕ} (e : l+2*p ≤ h) :
    (strips l h p).card = 2*p := by
  unfold strips
  rw [Finset.card_union_of_disjoint, Nat.card_Ico, Nat.card_Ico]
  · omega
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_Ico]
    omega

-- The parameter b is the parity of the number to be left behind.
def Band (S : Finset ℕ) (s b : ℕ) : Prop :=
  ∃ l h, l ≤ h ∧ l+h=s+1 ∧
    (S = Finset.Ico l h ∨ (b=0 ∧ ∃ p, l+2*p ≤ h ∧ S = strips l h p))

theorem band_reflect {S : Finset ℕ} {s b x : ℕ} (u : Band S s b) (e : x ∈ S) :
    ∃ y ∈ S, x+y=s := by
  obtain ⟨l,h,a,c,rfl|⟨_,p,t,rfl⟩⟩ := u
  · simp only [Finset.mem_Ico] at *
    exact ⟨s-x,by omega⟩
  · simp only [strips,Finset.mem_union,Finset.mem_Ico] at *
    exact ⟨s-x,by omega⟩

theorem band_trim {S : Finset ℕ} {s t a b : ℕ} (u : Band S s (a%2))
    (w : s+1=t ∨ t+1=s) (j : 0 < a) (k : a ≤ S.card)
    (r : a%2=0 → S.card%2=0 ∧ b=0) :
    ∃ T ⊆ S, T.card = S.card-a ∧ Band T t b := by
  obtain ⟨l,h,e,d,z⟩ := u
  by_cases odd : a%2=1
  · have v : S = Finset.Ico l h := z.resolve_right (by rintro ⟨p,_⟩; omega)
    subst S
    rw [Nat.card_Ico] at k ⊢
    let i := (a+(t-s))/2
    let f := (a+(s-t))/2
    refine ⟨Finset.Ico (l+i) (h-f),?_,?_,l+i,h-f,?_,?_,Or.inl rfl⟩
    · intro x
      simp only [Finset.mem_Ico]
      dsimp [i,f]
      omega
    · rw [Nat.card_Ico]
      dsimp [i,f]
      omega
    · dsimp [i,f]; omega
    · dsimp [i,f]; omega
  · obtain ⟨ev,rfl⟩ := r (by omega)
    let i := l+(t-s)
    let f := h-(s-t)
    let p := (S.card-a)/2
    have bound : S.card ≤ h-l := by
      rcases z with rfl|⟨_,v,q,rfl⟩
      · rw [Nat.card_Ico]
      · rw [strips_card q]; omega
    have q : i+2*p ≤ f := by dsimp [i,p,f]; omega
    refine ⟨strips i f p,?_,?_,i,f,by omega,?_,Or.inr ⟨rfl,p,q,rfl⟩⟩
    · intro x
      rcases z with rfl|⟨_,v,u,rfl⟩
      · simp only [strips,Finset.mem_union,Finset.mem_Ico]
        dsimp [i,f]
        omega
      · have := strips_card u
        have eq : p = (2*v-a)/2 := by unfold p; omega
        rw [eq]
        simp only [strips,Finset.mem_union,Finset.mem_Ico]
        dsimp [i,f]
        omega
    · rw [strips_card q]; dsimp [p]; omega
    · dsimp [i,f]; omega

end GracefulTreeLabelingAndDecompositions

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {L : ℕ → Finset V} {i n : ℕ}

def mass (L : ℕ → Finset V) (i n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ rest j => (L j).card + rest (j+1)) n i

theorem mass_zero (i : ℕ) : mass L i 0 = 0 := rfl

theorem mass_step (i n : ℕ) :
    mass L i (n+1) = (L i).card + mass L (i+1) n := rfl

-- Odd positive classes, then even positive classes, then empty classes.
def OrderedLoads (L : ℕ → Finset V) : Prop :=
  ∀ i j, i ≤ j → ((L i).card%2=0 → (L j).card%2=0) ∧ ((L i).card=0 → (L j).card=0)

theorem mass_even (o : OrderedLoads L) (e : (L i).card%2=0) :
    mass L i n % 2 = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [mass_step]
    have := ih ((o i (i+1) (by omega)).1 e)
    omega

theorem mass_idle (o : OrderedLoads L) (e : (L i).card=0) : mass L i n = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [mass_step,e,ih ((o i (i+1) (by omega)).2 e),Nat.add_zero]

theorem allocate (o : OrderedLoads L) (c σ : ℕ → ℕ)
    (step : ∀ i, σ i+1=σ (i+1) ∨ σ (i+1)+1=σ i)
    (link : ∀ j, j+1 < i+n → c j + c (j+1) = σ (j+1))
    (v : V) {S : Finset ℕ} (q : S.card = mass L i n)
    (shape : Band S (σ i) ((L i).card%2)) :
    ∃ g : ℕ → V, (∀ j, i ≤ j → j < i+n → ∀ x ∈ L j, ∃ y ∈ S, g y=x) ∧
      ∀ x ∈ S, ∃ j, i ≤ j ∧ j < i+n ∧ ∃ y ∈ S, g y ∈ L j ∧ gap (c j) y = gap (c i) x := by
  classical
  induction n generalizing S i with
  | zero =>
    rw [mass_zero,Finset.card_eq_zero] at q
    exact ⟨fun _ => v,fun j h b => by omega,by simp [q]⟩
  | succ n ih =>
    by_cases z : (L i).card = 0
    · rw [mass_idle o z,Finset.card_eq_zero] at q
      refine ⟨fun _ => v,?_,by simp [q]⟩
      intro j a _ x h
      rw [Finset.card_eq_zero.mp ((o i j a).2 z)] at h
      simp at h
    have eq := q
    rw [mass_step] at eq
    obtain ⟨T,sub,card,b⟩ := band_trim (b := (L (i+1)).card%2) shape (step i)
      (show 0 < (L i).card by omega) (by omega)
      (fun h => ⟨q ▸ mass_even o h,(o i (i+1) (by omega)).1 h⟩)
    obtain ⟨g,u,w⟩ := ih (i := i+1) (fun j a => link j (by omega)) (by omega) b
    let α : ↥(S \ T) ≃ ↥(L i) := Fintype.equivOfCardEq (by
      simp only [Fintype.card_coe,Finset.card_sdiff_of_subset sub]
      omega)
    let f := fun x => if h : x ∈ S \ T then (α ⟨x,h⟩).val else g x
    have keep : ∀ x ∈ T, f x = g x := fun x h => dite_eq_right
      (fun a => (Finset.mem_sdiff.mp a).2 h)
    refine ⟨f,?_,?_⟩
    · intro j a l x r
      by_cases ji : j = i
      · subst j
        obtain ⟨y,t⟩ := α.surjective ⟨x,r⟩
        exact ⟨y.val,(Finset.mem_sdiff.mp y.property).1,(dite_eq_left y.property).trans
          (congrArg Subtype.val t)⟩
      obtain ⟨y,h,e⟩ := u j (by omega) (by omega) x r
      exact ⟨y,sub h,(keep y h).trans e⟩
    · intro x h
      by_cases p : x ∈ T
      · have : 0 < T.card := Finset.card_pos.mpr ⟨x,p⟩
        have pos : 0 < n := by
          by_contra! a
          have z' : n=0 := by omega
          rw [z',mass_zero] at eq
          omega
        obtain ⟨y,t,s⟩ := band_reflect b p
        obtain ⟨j,d,l,r,e,mem,wt⟩ := w y t
        refine ⟨j,by omega,by omega,r,sub e,by rwa [keep r e],wt.trans ?_⟩
        have := link i (by omega)
        unfold gap
        omega
      · have a := Finset.mem_sdiff.mpr ⟨h,p⟩
        exact ⟨i,le_rfl,by omega,x,h,by rw [show f x = (α ⟨x,a⟩).val from dite_eq_left a]
                                        exact (α ⟨x,a⟩).property,rfl⟩

end GracefulTreeLabelingAndDecompositions

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}

theorem from_inverse (t : G.IsTree) (r : Fintype.card V = m+1) (g : ℕ → V)
    (surj : ∀ v, ∃ x ≤ m, g x=v)
    (span : ∀ d, 1 ≤ d → d ≤ m → ∃ x ≤ m, ∃ y ≤ m, G.Adj (g x) (g y) ∧ gap x y=d) :
    ∃ f, IsGraceful G m f ∧ ∀ x, x ≤ m → f (g x)=x := by
  classical
  let a : Fin (m+1) → V := fun x => g x.val
  have onto : Function.Surjective a := by
    intro v
    obtain ⟨x,l,e⟩ := surj v
    exact ⟨⟨x,by omega⟩,e⟩
  let j := Equiv.ofBijective a ((Fintype.bijective_iff_surjective_and_card a).mpr
    ⟨onto,(Fintype.card_fin _).trans r.symm⟩)
  let f : V → ℕ := fun v => (j.symm v).val
  have inv : ∀ x, x ≤ m → f (g x)=x := fun x h =>
    congrArg Fin.val (j.symm_apply_apply (⟨x,by omega⟩ : Fin (m+1)))
  refine ⟨f,graceful_of_cover ?_ ?_ (Fin.val_injective.comp j.symm.injective) ?_,inv⟩
  · have := t.card_edgeFinset; omega
  · intro v; exact Nat.le_of_lt_succ (j.symm v).isLt
  · intro d p q
    obtain ⟨x,i,y,k,u,w⟩ := span d p q
    exact ⟨_,_,u,by rw [inv x i,inv y k,w]⟩

def Off (S : Finset ℕ) (m x : ℕ) := x ≤ m ∧ x ∉ S

theorem label_crown (t : G.IsTree) (r : Fintype.card V = m+1)
    (L : ℕ → Finset V) (o : OrderedLoads L) (c σ : ℕ → ℕ)
    (step : ∀ i, σ i+1=σ (i+1) ∨ σ (i+1)+1=σ i)
    (n : ℕ) (link : ∀ j, j+1 < n → c j + c (j+1) = σ (j+1))
    (z : ℕ → V) (S : Finset ℕ) (q : S.card = mass L 0 n)
    (shape : Band S (σ 0) ((L 0).card%2)) (bd : ∀ y ∈ S, y ≤ m)
    (zero : 0 ∉ S) (stems : ∀ j, j < n → Off S m (c j) ∧ ∀ v ∈ L j, G.Adj (z (c j)) v)
    (vs : ∀ v, (∃ y, Off S m y ∧ z y=v) ∨ ∃ j, j < n ∧ v ∈ L j)
    (ds : ∀ d, 1 ≤ d → d ≤ m → (∃ x ∈ S, gap (c 0) x=d) ∨
      ∃ x y, Off S m x ∧ Off S m y ∧ G.Adj (z x) (z y) ∧ gap x y=d) :
    ∃ f, IsGraceful G m f ∧ f (z 0)=0 ∧ ∀ x, Off S m x → f (z x)=x := by
  obtain ⟨g,u,w⟩ := allocate (i := 0) (n := n) o c σ step
    (fun j e => link j (by omega)) (z 0) q shape
  let f := fun x => if x ∈ S then g x else z x
  have eq : ∀ x, Off S m x → f x=z x := fun x h => ite_eq_right h.2
  have onto : ∀ v, ∃ x ≤ m, f x=v := by
    intro v
    rcases vs v with ⟨y,d,e⟩|⟨j,h,e⟩
    · exact ⟨y,d.1,(eq _ d).trans e⟩
    obtain ⟨y,d,a⟩ := u j (by omega) (by omega) v e
    exact ⟨y,bd _ d,(ite_eq_left d).trans a⟩
  have allD : ∀ d, 1 ≤ d → d ≤ m → ∃ x ≤ m, ∃ y ≤ m, G.Adj (f x) (f y) ∧ gap x y=d := by
    intro d p a
    rcases ds d p a with ⟨x,h,l⟩|⟨x,y,h,k,e,b⟩
    · obtain ⟨j,_,rj,y,b,jy,w'⟩ := w x h
      obtain ⟨b',e⟩ := stems j (by omega)
      exact ⟨_,b'.1,y,bd _ b,by rw [eq _ b',show f y = g y from ite_eq_left b]; exact e _ jy,
        w'.trans l⟩
    · exact ⟨x,h.1,y,k.1,by rwa [eq x h,eq y k],b⟩
  obtain ⟨a,b,i⟩ := from_inverse t r f onto allD
  have fixed : ∀ x, Off S m x → a (z x)=x := fun x h => by rw [← eq x h];exact i x h.1
  exact ⟨a,b,fixed 0 ⟨Nat.zero_le _,zero⟩,fixed⟩

end GracefulTreeLabelingAndDecompositions
