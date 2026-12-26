import NetSlices
import BernsteinSound
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2800000

noncomputable section
namespace NetRestriction
open BernsteinSound NetHalves NetSlices SlotArithmetic

def decode (u : ℕ) (v : ℕ) : ℝ := (v:ℝ) - ↑(2^(u-2):ℕ)
def val (u k s g b p : ℕ) := fun i => decode u (line u k s g b p i)
def castNet (u k s n p : ℕ) := gather (u*s) (keep u (s*k*n)) (stripe u n k s)
  (plane u n k s (k-1)) (k-1) p

def ev (n : ℕ) (x : ℝ) (f : ℕ → ℝ) := eval (1-x) x (n-1) f 0

def unit (x : ℝ) := 0 ≤ x ∧ x ≤ 1

theorem mono (n : ℕ) (x : ℝ) (hx : unit x) (f g : ℕ → ℝ) (hn : 0 < n)
    (h : ∀ i < n, f i ≤ g i) : ev n x f ≤ ev n x g :=
  monotone _ _ (sub_nonneg.mpr hx.2) hx.1 f g _ _ (fun j hj => h _ (by omega))

theorem linear (m : ℕ) (y a b : ℝ) (f g : ℕ → ℝ) (i : ℕ) :
    eval (1-y) y m (fun j => a*f j+b*g j) i =
      a*eval (1-y) y m f i + b*eval (1-y) y m g i := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => simp only [eval,ih]; ring

theorem swap (m n : ℕ) (x y : ℝ) (f : ℕ → ℕ → ℝ) :
    ev m x (fun i => ev n y (f i)) = ev n y (fun j => ev m x (fun i => f i j)) := by
  have e (r i : ℕ) : eval (1-x) x r (fun h => ev n y (f h)) i =
      ev n y (fun j => eval (1-x) x r (fun h => f h j) i) := by
    induction r generalizing i with
    | zero => rfl
    | succ r ih =>
      rw [eval,ih,ih]
      unfold ev
      simp only [eval,linear]
  exact e _ _

theorem trunc (u n : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    decode u (mix n f i) ≤ eval (1/2) (1/2) n (fun j => decode u (f j)) i := by
  induction n generalizing f i with
  | zero => exact le_rfl
  | succ n ih =>
    rw [mix]
    change _ ≤ eval (1/2) (1/2) 1 (eval (1/2) (1/2) n (fun j => decode u (f j))) i
    rw [← interchange]
    apply (ih _ i).trans
    apply monotone _ _ (by norm_num) (by norm_num)
    intro j _
    simp only [decode,eval]
    have h : 2 * (↑((f (i+j)+f (i+j+1))/2):ℝ) ≤ f (i+j) + (f (i+j+1):ℝ) := by
      exact_mod_cast Nat.mul_div_le (f (i+j)+f (i+j+1)) 2
    linarith

theorem leftEnd (f : ℕ → ℝ) (n i : ℕ) : eval 1 0 n f i = f i := by
  induction n with
  | zero => rfl
  | succ n ih => simp [eval,ih]

theorem rightEnd (f : ℕ → ℝ) (n i : ℕ) : eval 0 1 n f i = f (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [eval,ih,show i+1+n=i+(n+1) by omega]

theorem mid (n : ℕ) (f : ℕ → ℝ) :
    eval (1/2) (1/2) (n+1) f =
      eval (1/2) (1/2) n (eval (1/2) (1/2) 1 f) := by
  funext i
  rw [interchange]
  rfl

theorem rightChart (f : ℕ → ℝ) (n i : ℕ) :
    chart (1/2) (1/2) 0 1 n f i = eval (1/2) (1/2) (n-i) f i := by
  unfold chart
  simp_rw [show eval 0 1 i f = fun j => f (j+i) by funext j; exact rightEnd f i j]
  generalize n-i = k
  have e (j : ℕ) : eval (1/2) (1/2) k (fun z => f (z+i)) j = eval (1/2) (1/2) k f (j+i) := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      simp only [eval,ih,show j+1+i=j+i+1 by omega]
  simpa only [zero_add] using e 0

theorem branch (u k s n p : ℕ) (hu : 2 ≤ u) (hk : 0 < k) (hp : clean u p)
    (x : ℝ) (hx : unit x) :
    ∃ q y, (q = (castNet u k s n p).1 ∨ q = (castNet u k s n p).2) ∧ unit y ∧ clean u q ∧
      ∀ g < n, ∀ b < s, ev k y (val u k s g b q) ≤ ev k x (val u k s g b p) := by
  have hc : clean u (castNet u k s n p).1 ∧ clean u (castNet u k s n p).2 :=
    clear _ _ _ _ _ _ _ (by omega) hp
  have hd (g b i : ℕ) (hg : g < n) (hb : b < s) (hi : i < k) :
      val u k s g b (castNet u k s n p).1 i ≤ chart 1 0 (1/2) (1/2) (k-1) (val u k s g b p) i ∧
      val u k s g b (castNet u k s n p).2 i ≤ chart (1/2) (1/2) 0 1 (k-1) (val u k s g b p) i := by
    obtain ⟨l,r⟩ := sides u n k s g b i (k-1) 0 p (by omega) hg hb hi (by omega) hp
    simp only [Nat.mul_zero,Nat.shiftLeft_zero,Nat.zero_add,Nat.sub_zero,
      ite_eq_left (show 0 ≤ i ∧ i ≤ k-1 by omega),ite_eq_left (show i ≤ k-1 by omega)] at l r
    rw [rightChart]
    unfold val castNet
    rw [l,r,chart,leftEnd]
    exact ⟨trunc _ _ _ _,trunc _ _ _ _⟩
  obtain ⟨hl,hr⟩ := hx
  rcases le_total x (1/2) with he|he
  · refine ⟨_,2*x,Or.inl rfl,⟨by linarith,by linarith⟩,hc.1,?_⟩
    intro g hg b hb
    apply (mono k (2*x) ⟨by linarith,by linarith⟩ _ _ hk
      (fun i hi => (hd g b i hg hb hi).1)).trans
    unfold ev
    rw [project,show (1-2*x)*1+2*x*(1/2)=1-x by ring,show (1-2*x)*0+2*x*(1/2)=x by ring]
  · refine ⟨_,2*x-1,Or.inr rfl,⟨by linarith,by linarith⟩,hc.2,?_⟩
    intro g hg b hb
    apply (mono k (2*x-1) ⟨by linarith,by linarith⟩ _ _ hk
      (fun i hi => (hd g b i hg hb hi).2)).trans
    unfold ev
    rw [project,show (1-(2*x-1))*(1/2)+(2*x-1)*0=1-x by ring,
      show (1-(2*x-1))*(1/2)+(2*x-1)*1=x by ring]
end NetRestriction

#print axioms NetRestriction.mono
#print axioms NetRestriction.linear
#print axioms NetRestriction.swap
#print axioms NetRestriction.trunc
#print axioms NetRestriction.leftEnd
#print axioms NetRestriction.rightEnd
#print axioms NetRestriction.mid
#print axioms NetRestriction.rightChart
#print axioms NetRestriction.branch
