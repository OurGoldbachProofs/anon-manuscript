import VizingCartesianDominationSystems.VcdIndependent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} (G : SimpleGraph V)

def Joined (S : Finset V) : Prop :=
  ∀ p : V → Prop, (∀ x ∈ S, ∀ y ∈ S, Near G x y → p x → p y) →
    ∀ x ∈ S, ∀ y ∈ S, p x → p y

def Simplicial (S : Finset V) (x : V) : Prop :=
  ∀ y ∈ S, ∀ z ∈ S, Near G x y → Near G x z → Near G y z

def Chordal : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ x ∈ S, Simplicial G S x

theorem joined_one (x : V) : Joined G {x} := by
  intro p _ y hy z hz hp
  simp only [Finset.mem_singleton] at hy hz
  exact (hy.trans hz.symm) ▸ hp

theorem joined_add [DecidableEq V] {S : Finset V} (hs : Joined G S)
    {x y : V} (hx : x ∈ S) (hxy : Near G x y) : Joined G (insert y S) := by
  intro p h a ha b hb hp
  have h1 : ∀ u ∈ S, ∀ v ∈ S, Near G u v → p u → p v :=
    fun u hu v hv => h _ (Finset.mem_insert_of_mem hu) _ (Finset.mem_insert_of_mem hv)
  have h2 : p x := by
    rcases Finset.mem_insert.mp ha with rfl|he
    · exact h _ ha _ (Finset.mem_insert_of_mem hx) (turn G hxy) hp
    · exact hs _ h1 _ he _ hx hp
  rcases Finset.mem_insert.mp hb with rfl|he
  · exact h _ (Finset.mem_insert_of_mem hx) _ hb hxy h2
  · exact hs _ h1 _ hx _ he h2

theorem joined_neighbor {S : Finset V} (hs : Joined G S)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    ∃ z ∈ S, z ≠ x ∧ Near G x z := by
  by_contra! hn
  exact hne (hs (x = ·) (by
    intro a _ b hb he ha
    rw [← ha] at he
    exact (by by_contra h; exact hn b hb (Ne.symm h) he)) x hx y hy rfl)

theorem joined_delete [DecidableEq V] {S : Finset V} {x z : V}
    (hs : Joined G S) (hp : Simplicial G S x)
    (hz : z ∈ S) (hne : z ≠ x) (hxz : Near G x z) : Joined G (S.erase x) := by
  intro p h a ha b hb ht
  let f := fun y => if y = x then z else y
  have hm (y : V) (hy : y ∈ S) : f y ∈ S.erase x := by
    unfold f
    split
    · exact Finset.mem_erase.mpr ⟨hne,hz⟩
    · exact Finset.mem_erase.mpr ⟨by assumption,hy⟩
  have he (u : V) (hu : u ∈ S) (v : V) (hv : v ∈ S) (huv : Near G u v) :
      Near G (f u) (f v) := by
    unfold f
    split_ifs with h1 h2 h3
    · exact near_self G _
    · exact hp _ hz _ hv hxz (h1 ▸ huv)
    · exact hp _ hu _ hz (turn G (by rw [← h3]; exact huv)) hxz
    · exact huv
  obtain ⟨han,has⟩ := Finset.mem_erase.mp ha
  obtain ⟨hbn,hbs⟩ := Finset.mem_erase.mp hb
  have hi := hs (fun y => p (f y)) (fun u hu v hv huv =>
    h _ (hm u hu) _ (hm v hv) (he _ hu _ hv huv)) a has b hbs
  simp only [f, han, hbn, ↓reduceIte] at hi
  exact hi ht

end VizingCartesianDominationSystems
