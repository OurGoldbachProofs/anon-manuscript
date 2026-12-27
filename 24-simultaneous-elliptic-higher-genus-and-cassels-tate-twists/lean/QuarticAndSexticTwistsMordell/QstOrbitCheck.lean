module
public import QuarticAndSexticTwistsMordell.QstOrbitLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

lemma orbitPin {p : ℕ} {k : ℤ} (hp : p.Prime) (hd : (p:ℤ)*k ≠ 0)
    (hc : (p:ℤ) ∣ (p.choose 2 : ℤ) * k) {f : Trio → Trio} (hl : tLinear f)
    (hn : tNear f (p*k)) {x y : Trio} (hx : x.2.2 = 0) (hy : y.2.2 = 0)
    (hr : (f y).2.2 % (p*k*p : ℤ) ≠ 0) {a b : ℕ} (h : f^[a] x = f^[b] y)
    (hi : Function.Injective f) : x = y := by
  have hdiff (u : Trio) (j : ℕ) (he : f y = y + (p*k : ℤ) • f^[j] u) : ¬ (p:ℤ) ∣ u.2.2 := by
    rintro ⟨m,hm⟩
    obtain ⟨v,hv⟩ := hn.iter j u
    apply hr
    rw [he, hv, Prod.snd_add, Prod.snd_add, hy, trioEnd, Prod.snd_add, Prod.snd_add,
      trioEnd, hm]
    exact Int.emod_eq_zero_of_dvd ⟨m + k*v.2.2, by ring⟩
  rcases le_total b a with hle|hle
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Function.iterate_add_apply] at h
    have he := hi.iterate b h
    obtain ⟨u,hu⟩ := hn x
    have hf : f y = y + (p*k:ℤ) • f^[n] u := by
      rw [← he, ← Function.iterate_succ_apply' f n x, Function.iterate_succ_apply,
        hu, hl.iter n x u _]
    have hn0 := orbitSimple hp hc hx n hl hn hd hu (hdiff u n hf) (he ▸ hy)
    simpa [hn0] using he
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Function.iterate_add_apply] at h
    have he := hi.iterate a h
    obtain ⟨u,hu⟩ := hn y
    have hn0 := orbitSimple hp hc hy n hl hn hd hu (hdiff u 0 hu) (he ▸ hx)
    simpa [hn0] using he

def tDiv (d : ℤ) (w : Trio) : Prop := d ∣ w.1 ∧ d ∣ w.2.1 ∧ d ∣ w.2.2
instance (d : ℤ) (w : Trio) : Decidable (tDiv d w) := by unfold tDiv; infer_instance

lemma tDiv_near {d : ℤ} {x y : Trio} (h : tDiv d (y-x)) : ∃ v, y = x + d • v := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
  refine ⟨(a,b,c),?_⟩
  simp only [Prod.fst_sub,Prod.snd_sub] at ha hb hc
  ext <;> simp <;> linarith

lemma orbitNear {f : Trio → Trio} {d : ℤ} (h : tLinear f)
    (hb : ∀ e ∈ ([(1,0,0),(0,1,0),(0,0,1)] : List Trio), tDiv d (f e - e)) :
    tNear f d := by
  obtain ⟨a,ha⟩ := tDiv_near (hb (1,0,0) (by decide))
  obtain ⟨b,hb'⟩ := tDiv_near (hb (0,1,0) (by decide))
  obtain ⟨c,hc⟩ := tDiv_near (hb (0,0,1) (by decide))
  have hf : f 0 = 0 := by simpa using (h 0 0 1).symm
  rintro ⟨x,y,z⟩
  refine ⟨x • a + y • b + z • c,?_⟩
  have he : ((x,y,z) : Trio) = 0 + x • ((1,0,0) : Trio) + y • ((0,1,0) : Trio) +
      z • ((0,0,1) : Trio) := by ext <;> simp
  rw [he,h,h,h,ha,hb',hc,hf]
  module

lemma orbitFilter {f : Trio → Trio} (fl : tLinear f) (fi : Function.Injective f)
    (ok : Trio → Prop) (zero : ∀ w, ok w → w.2.2 = 0)
    {p d : ℕ} {k : ℤ} (hp : p.Prime) (hd : 0 < d) (hk : (p:ℤ)*k ≠ 0)
    (hc : (p : ℤ) ∣ (p.choose 2 : ℤ) * k)
    (hn : ∀ e ∈ ([(1,0,0),(0,1,0),(0,0,1)] : List Trio), tDiv (p*k) (f^[d] e - e))
    {s : Trio}
    (test : ∀ i : Fin d, let w := f^[i.val] s
      w.2.2 % (p*k:ℤ) = 0 → ok w ∧ (f^[d] w).2.2 % (p*k*p:ℤ) ≠ 0)
    {x : Trio} (hw : ∃ i j : ℕ, f^[i] x = f^[j] s) (hx : x.2.2 = 0) : ok x := by
  obtain ⟨i,j,he⟩ := hw
  have hl := fl.iter d
  have hg := orbitNear hl hn
  let a := d*i - i
  have he' : d*i = a + i := (Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hd)).symm
  have h : (f^[d])^[i] x = (f^[d])^[(a+j)/d] (f^[(a+j)%d] s) := by
    rw [← Function.iterate_mul, ← Function.iterate_mul, ← Function.iterate_add_apply,
      Nat.div_add_mod, he', Function.iterate_add_apply, he, Function.iterate_add_apply]
  obtain ⟨u,hu⟩ := hg.iter i x
  obtain ⟨v,hv⟩ := hg.iter ((a+j)/d) (f^[(a+j)%d] s)
  have hres : (f^[(a+j)%d] s).2.2 % (p*k:ℤ) = 0 := by
    rw [hu,hv] at h
    have ht := congrArg (fun w : Trio => w.2.2) h
    simp only [Prod.snd_add, trioEnd,hx] at ht
    exact Int.emod_eq_zero_of_dvd ⟨u.2.2 - v.2.2,by linear_combination -ht⟩
  obtain ⟨ha,hr⟩ := test ⟨_,Nat.mod_lt (a+j) hd⟩ hres
  rwa [orbitPin hp hk hc hl hg hx (zero _ ha) hr h (fi.iterate _)]

lemma orbitCert {p d : ℕ} {k : ℤ} (hp : p.Prime) (hd : 0 < d) (hk : (p:ℤ)*k ≠ 0)
    (hc : (p : ℤ) ∣ (p.choose 2 : ℤ) * k)
    (hn : ∀ e ∈ ([(1,0,0),(0,1,0),(0,0,1)] : List Trio), tDiv (p*k) (uStep^[d] e - e))
    {s : Trio}
    (test : ∀ i : Fin d, let w := uStep^[i.val] s
      w.2.2 % (p*k:ℤ) = 0 → zeroAccept w ∧ (uStep^[d] w).2.2 % (p*k*p:ℤ) ≠ 0)
    {x : Trio} (hw : inOrbit x s) (hx : x.2.2 = 0) : zeroAccept x := by
  have hz (v : Trio) (hv : zeroAccept v) : v.2.2 = 0 := by
    rcases hv with rfl|rfl|rfl|rfl|rfl <;> rfl
  have hi : Function.LeftInverse vStep uStep := vuStep
  exact orbitFilter uLinear hi.injective zeroAccept hz hp hd hk hc hn test hw hx

def seed24 (s : Trio) : Prop :=
  s = (1,-1,0) ∨ s = (2,0,0) ∨ s = (0,0,1) ∨ s = (-2,-1,0)

lemma orbitZero {x s : Trio} (hs : seed24 s) (hx : inOrbit x s) (hz : x.2.2 = 0) :
    zeroAccept x := by
  rcases hs with rfl|rfl|rfl|rfl
  · apply orbitCert (p := 83) (d := 82) (k := 1) _ _ _ _ _ _ hx hz
    all_goals decide +kernel
  · apply orbitCert (p := 3) (d := 3) (k := 1) _ _ _ _ _ _ hx hz
    all_goals decide +kernel
  · apply orbitCert (p := 2) (d := 4) (k := 2) _ _ _ _ _ _ hx hz
    all_goals decide +kernel
  · apply orbitCert (p := 2) (d := 4) (k := 2) _ _ _ _ _ _ hx hz
    all_goals decide +kernel

end QuarticAndSexticTwistsMordell
