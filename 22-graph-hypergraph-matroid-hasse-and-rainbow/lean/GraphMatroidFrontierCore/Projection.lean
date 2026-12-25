import GraphMatroidFrontierCore.Packets
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push

namespace GraphMatroidFrontier
open Function
abbrev V (F : Type) := F × F
abbrev Pattern (F : Type) := V F → V F → Prop
abbrev Frame (F : Type) := F × V F × V F
variable {F : Type} [Field F]

def skew (t : F) (x : V F) : V F := (x.1+t*x.2,x.2)
def loc (t : F) (a x : V F) := skew t x + a
def rotate (g : Frame F) (s : Pattern F) : Pattern F :=
  fun x y => s (loc g.1 g.2.1 x) (loc g.1 g.2.2 y)
def joinFrame (a b : Frame F) : Frame F :=
  (a.1+b.1,loc a.1 a.2.1 b.2.1,loc a.1 a.2.2 b.2.2)
def revFrame (a : Frame F) : Frame F :=
  (-a.1,-skew (-a.1) a.2.1,-skew (-a.1) a.2.2)

theorem loc_zero (x : V F) : loc 0 0 x = x := by
  ext <;> simp [loc,skew]

theorem loc_join (r t : F) (x a b : V F) :
    loc (r+t) (loc r a b) x = loc r a (loc t b x) := by
  ext <;> simp [loc,skew] <;> ring

theorem loc_bij (t : F) (a : V F) : Bijective (loc t a) := by
  let e : V F ≃ V F :=
    { toFun := loc t a
      invFun := loc (-t) (-skew (-t) a)
      left_inv := fun x => by ext <;> simp [loc,skew]; ring
      right_inv := fun x => by ext <;> simp [loc,skew]; ring }
  exact e.bijective

theorem rotate_join (a b : Frame F) (s : Pattern F) :
    rotate (joinFrame a b) s = rotate b (rotate a s) := by
  funext x y
  simp [rotate,joinFrame,loc_join]

def pushFrame (a : Frame F) : Frame F ≃ Frame F where
  toFun := joinFrame a
  invFun := joinFrame (revFrame a)
  left_inv b := by ext <;> simp [joinFrame,revFrame,loc,skew] <;> ring
  right_inv b := by ext <;> simp [joinFrame,revFrame,loc,skew] <;> ring

def pullFrame (a : Frame F) : Frame F ≃ Frame F where
  toFun b := joinFrame b a
  invFun b := joinFrame b (revFrame a)
  left_inv b := by ext <;> simp [joinFrame,revFrame,loc,skew] <;> ring
  right_inv b := by ext <;> simp [joinFrame,revFrame,loc,skew] <;> ring

def frames (F : Type) [Field F] : Moves (Frame F) (Pattern F) where
  act := rotate
  unit s := ⟨(0,0,0),by funext x y; simp [rotate,loc_zero]⟩
  rebase a := ⟨pushFrame a,rotate_join a⟩

theorem rotate_inj (a : Frame F) : Injective (rotate a) := by
  intro s t h
  funext x y
  obtain ⟨u,rfl⟩ := (loc_bij a.1 a.2.1).surjective x
  obtain ⟨v,rfl⟩ := (loc_bij a.1 a.2.2).surjective y
  exact congrFun (congrFun h u) v

theorem block_power {p : ℕ} [Fact p.Prime] (s : Pattern (ZMod p)) :
    ∃ k ≤ 5, Nat.card ((frames _).block s) = p^k := by
  apply (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
  have h := (frames _).blockDvd (fun a => ⟨pullFrame a,fun b => rotate_join b a⟩) rotate_inj s
  simpa [Frame,V,Nat.card_prod,Nat.card_zmod,show p*(p*p*(p*p)) = p^5 by ring] using h

def slide (b : V F) (s : Pattern F) : Pattern F := fun x y => s x (y+b)

theorem slide_mem (s : Pattern F) (b : V F) : slide b s ∈ (frames _).block s := by
  refine ⟨(0,0,b),?_⟩
  change rotate _ _ = _
  funext x y
  simp [rotate,slide,loc,skew]

def rigid (s : Pattern F) : Prop := Injective fun b => slide b s

theorem periodic {s : Pattern F} (h : ¬ rigid s) :
    ∃ v : V F, v ≠ 0 ∧ ∀ x y, s x y → s x (y+v) := by
  unfold rigid Injective at h
  push Not at h
  obtain ⟨a,b,hab,hn⟩ := h
  refine ⟨b-a,sub_ne_zero.mpr (Ne.symm hn),fun x y hy => ?_⟩
  have he : s x (y-a+a) = s x (y-a+b) := congrFun (congrFun hab x) (y-a)
  rw [sub_add_cancel,show y-a+b = y+(b-a) by abel] at he
  exact he.mp hy

end GraphMatroidFrontier
