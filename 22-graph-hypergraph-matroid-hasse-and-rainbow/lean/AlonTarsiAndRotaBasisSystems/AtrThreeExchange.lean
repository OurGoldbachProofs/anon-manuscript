import AlonTarsiAndRotaBasisSystems.AtrThreeCore

/-!
# Two finite implications in rank three

These deductions use only the two exchange implications and permutations
of row and triple hypotheses. A subscript on a local proposition indexes
a cut. Positive and negative hypotheses refer to lexicographically ordered
three-subsets of the nine row positions, numbered from one.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Order.Three

variable {X : Type*} {M : Matroid X} {A B C : Set X}
variable {a b c d e f g h i : X}


theorem indirect {P : Prop} (h : (P → False) → False) : P := Classical.byContradiction h

theorem NoPair.single (n : NoPair M A B C) : NoSingle M A B C := by
  intro a b c d e f g h i u v w x
  have h29 : ¬ Tri M b f h := fun p45 => n u v.acb w x p45
  have h30 : ¬ Tri M c f h := fun p60 => n u.acb v.acb w x p60
  have h31 : ¬ Tri M b f i := fun p46 => n u v.acb w.acb x p46
  have h32 : ¬ Tri M c f i := fun p61 => n u.acb v.acb w.acb x p61
  have h33 : ¬ Tri M f h i := fun p83 => Tri.fork p83.cab (Tri.cab (indirect (fun m34 => (Tri.fork p83.bac (Tri.cab (indirect (fun m33 =>
      (Tri.fork p83 (Tri.cab (indirect (fun m31 => (Tri.branch u.tri.bca p83.cab m34 m31 m33)))) (fun t => h29 t.cab) (fun t => h30 t.cab)))))
      (fun t => h29 t.cba) (fun t => h30 t.cba))))) (fun t => h31 t.cba) (fun t => h32 t.cba)
  have h34 : ¬ Tri M f g i := fun p82 => Tri.branch p82.acb u.tri (fun t => (fun p25 => (Tri.fork p82.cab (Tri.cab (indirect (fun m34 =>
      (Tri.branch p82.acb (indirect (fun m33 => (n u.acb v.cab w.cab p25 (indirect (fun m52 => (n u v.cab w.cab p25 (indirect (fun m37 =>
      (Tri.branch u.tri.bca w.tri.cab m34 (fun p32 => (Tri.fork x.cba p32.cab (fun t => m37 t.cba) (fun t => m52 t.cba))) m33))))))))) (fun t =>
      h31 t.cab) (fun t => h32 t.cab) (fun t => h33 t.acb))))) (fun t => h31 t.cba) (fun t => h32 t.cba))) t.cab) (fun t => h31 t.cab) (fun t =>
      h32 t.cab)
  have h35 : ¬ Tri M d f i := fun p71 => Tri.fork p71.cba w.tri.cab (fun t => h34 t.bca) (fun t => h33 t.bca)
  have h36 : ¬ Tri M f g h := fun p81 => Tri.branch p81.acb u.tri (fun t => (fun p24 => (Tri.fork p81.cab (Tri.cab (indirect (fun m33 =>
      (Tri.branch p81.acb (Tri.cab (indirect (fun m34 => (n u.acb v.cab w.bac p24 (indirect (fun m52 => (n u v.cab w.bac p24 (indirect (fun m37
      => (Tri.branch u.tri.bca w.tri.cab m34 (fun p32 => (Tri.fork x.cba p32.cab (fun t => m37 t.cba) (fun t => m52 t.cba))) m33)))))))))) h33
      (fun t => h29 t.cab) (fun t => h30 t.cab))))) (fun t => h29 t.cba) (fun t => h30 t.cba))) t.cab) (fun t => h29 t.cab) (fun t => h30 t.cab)
  have h37 : ¬ Tri M d f h := fun p70 => Tri.fork p70.cba w.tri.bca (fun t => h33 t.bac) (fun t => h36 t.bca)
  have h38 : ¬ Tri M d f g := fun p69 => Tri.fork p69.cba w.tri.acb (fun t => h34 t.bac) (fun t => h36 t.bac)
  exact Tri.branch v.tri.acb w.tri.cab h35 h38 h37

set_option maxHeartbeats 4000000 in
theorem NoPack.pair (n : NoPack M A B C) : NoPair M A B C := by
  intro a b c d e f g h i u v w x y
  have h196 : Tri M b c h → (¬ Tri M c d h) → (¬ Tri M c e h) → (¬ Tri M c f h) → False := fun p33 m53 m57 m60 => Tri.branch p33.bca v.tri (fun t
      => m53 t.acb) (fun t => m57 t.acb) (fun t => m60 t.acb)
  have h197 : Tri M b e h → (¬ Tri M e h i) → (¬ Tri M e g h) → False := fun p42 m80 m78 => Tri.fork p42.cba w.tri.bca (fun t => m80 t.bac) (fun
      t => m78 t.bca)
  have h198 : Tri M b f h → (¬ Tri M b h i) → (¬ Tri M f h i) → False := fun p45 m49 m83 => Tri.fork w.tri.bca p45.cab (fun t => m49 t.cab) (fun
      t => m83 t.cab)
  have h199 : Tri M e f i → (¬ Tri M f g i) → (¬ Tri M f h i) → False := fun p77 m82 m83 => Tri.fork p77.cba w.tri.cab (fun t => m82 t.bca) (fun
      t => m83 t.bca)
  have h200 : Tri M e h i → (¬ Tri M d e i) → (¬ Tri M e f i) → False := fun p80 m68 m77 => Tri.fork p80.acb v.tri.bac (fun t => m68 t.cab) (fun
      t => m77 t.acb)
  have h201 : (¬ Tri M e f i) → (¬ Tri M e f g) → (¬ Tri M e f h) → False := fun m77 m75 m76 => Tri.branch v.tri.bca w.tri.cab m77 m75 m76
  have h202 : Tri M b c h → (¬ Tri M b c d) → (¬ Tri M b c e) → (¬ Tri M b c f) → False := fun p33 m29 m30 m31 => Tri.branch p33 v.tri m29 m30
      m31
  have h203 : Tri M e f h → (¬ Tri M f h i) → (¬ Tri M f g h) → False := fun p76 m83 m81 => Tri.fork p76.cba w.tri.bca (fun t => m83 t.bac) (fun
      t => m81 t.bca)
  have h204 : Tri M c e f → (¬ Tri M c f i) → (¬ Tri M c f g) → (¬ Tri M c f h) → False := fun p55 m61 m59 m60 => Tri.branch p55.acb w.tri.cab
      m61 m59 m60
  have h205 : Tri M c h i → (¬ Tri M c d i) → (¬ Tri M c e i) → (¬ Tri M c f i) → False := fun p64 m54 m58 m61 => Tri.branch p64.acb v.tri (fun t
      => m54 t.acb) (fun t => m58 t.acb) (fun t => m61 t.acb)
  have h206 : Tri M c e i → (¬ Tri M e f i) → (¬ Tri M c e f) → False := fun p58 m77 m55 => Tri.fork v.tri.bca p58.bca m77 (fun t => m55 t.cab)
  have h207 : Tri M b f i → (¬ Tri M b g i) → (¬ Tri M f g i) → False := fun p46 m48 m82 => Tri.fork w.tri.cab p46.cab (fun t => m48 t.cba) (fun
      t => m82 t.cba)
  have h208 : (¬ Tri M d h i) → (¬ Tri M e h i) → (¬ Tri M f h i) → False := fun m74 m80 m83 => Tri.branch w.tri.bca v.tri (fun t => m74 t.cab)
      (fun t => m80 t.cab) (fun t => m83 t.cab)
  have h209 : Tri M c f h → (¬ Tri M c h i) → (¬ Tri M c g h) → False := fun p60 m64 m62 => Tri.fork p60.cab w.tri.bca (fun t => m64 t.bac) (fun
      t => m62 t.bca)
  have h210 : Tri M c h i → (¬ Tri M e h i) → (¬ Tri M c e h) → False := fun p64 m80 m57 => Tri.fork y.cba p64.bca (fun t => m80 t.bac) (fun t =>
      m57 t.cba)
  have h211 : Tri M f g h → (¬ Tri M b f h) → (¬ Tri M b g h) → False := fun p81 m45 m47 => Tri.fork y.cab p81.cab (fun t => m45 t.bca) (fun t =>
      m47 t.bca)
  have h212 : Tri M a d i → Tri M c f g → False := fun p18 p59 => n u v w.cba p18 y p59
  have h213 : Tri M c e i → (¬ Tri M c g i) → (¬ Tri M c h i) → False := fun p58 m63 m64 => Tri.fork p58.cab w.tri.cab (fun t => m63 t.bca) (fun
      t => m64 t.bca)
  have h214 : Tri M a f g → Tri M c d i → False := fun p23 p54 => n u v.cba w p23 y p54
  have h215 : Tri M e f i → (¬ Tri M e h i) → (¬ Tri M f h i) → False := fun p77 m80 m83 => Tri.fork w.tri.cba p77.cab (fun t => m80 t.cba) (fun
      t => m83 t.cba)
  have h216 : Tri M a f i → Tri M c d g → False := fun p25 p52 => n u v.cba w.cba p25 y p52
  have h217 : Tri M c f h → (¬ Tri M c h i) → (¬ Tri M f h i) → False := fun p60 m64 m83 => Tri.fork w.tri.bca p60.cab (fun t => m64 t.cab) (fun
      t => m83 t.cab)
  have h218 : Tri M e f h → (¬ Tri M e h i) → (¬ Tri M f h i) → False := fun p76 m80 m83 => Tri.fork w.tri.bca p76.cab (fun t => m80 t.cab) (fun
      t => m83 t.cab)
  have h219 : Tri M a c d → (¬ Tri M c d i) → (¬ Tri M c d g) → (¬ Tri M c d h) → False := fun p8 m54 m52 m53 => Tri.branch p8.bca w.tri.cab m54
      m52 m53
  have h220 : Tri M b f i → (¬ Tri M f g i) → (¬ Tri M f h i) → False := fun p46 m82 m83 => Tri.fork p46.cba w.tri.cab (fun t => m82 t.bca) (fun
      t => m83 t.bca)
  have h221 : Tri M f h i → (¬ Tri M a c i) → (¬ Tri M a c f) → (¬ Tri M a c h) → False := fun p83 m13 m10 m12 => Tri.branch u.tri.acb p83.cab
      m13 m10 m12
  have h222 : Tri M e f i → (¬ Tri M a f i) → (¬ Tri M b f i) → (¬ Tri M c f i) → False := fun p77 m25 m46 m61 => Tri.branch p77.bca u.tri (fun t
      => m25 t.cab) (fun t => m46 t.cab) (fun t => m61 t.cab)
  have h223 : ¬ Tri M c f i := fun p61 => n u v w x y p61
  have h224 : Tri M e f g → (¬ Tri M a e g) → (¬ Tri M a f g) → False := fun p75 m20 m23 => Tri.fork x.cab p75.cab (fun t => m20 t.bca) (fun t =>
      m23 t.bca)
  have h225 : Tri M e f g → (¬ Tri M e g i) → (¬ Tri M f g i) → False := fun p75 m79 m82 => Tri.fork w.tri.acb p75.cab (fun t => m79 t.cab) (fun
      t => m82 t.cab)
  have h226 : Tri M b c i → Tri M d f i → (¬ Tri M c d i) → False := fun p34 p71 m54 => Tri.fork p34.cba p71.cab (fun t => m54 t.bca) (fun t =>
      h223 t.bca)
  have h227 : Tri M d h i → (¬ Tri M d f i) → (¬ Tri M d f h) → False := fun p74 m71 m70 => Tri.fork v.tri.acb p74.acb m71 m70
  have h228 : Tri M c f h → Tri M a e g → Tri M b h i → Tri M d e i → False := fun p60 p20 p49 p68 => n u v w.acb x (indirect (fun m43 => (n u
      v.bac w.acb p20 (indirect (fun m39 => (Tri.fork p49.cab p68.cab (fun t => m39 t.bca) (fun t => m43 t.bca)))) p60))) p60
  have h230 : (¬ Tri M c f h) → (¬ Tri M c h i) → Tri M f h i → False := fun m60 m64 p83 => Tri.fork (Tri.cba (indirect (fun m13 => (Tri.fork
      (Tri.cba (indirect (fun m10 => (Tri.fork (Tri.cba (indirect (fun m12 => (h221 p83 m13 m10 m12)))) p83.bca (fun t => m64 t.bac) (fun t =>
      m60 t.bca))))) p83.acb (fun t => h223 t.bac) (fun t => m60 t.bac))))) p83.cab (fun t => h223 t.bca) (fun t => m64 t.bca)
  have h231 : (¬ Tri M c h i) → Tri M d f i → Tri M d g i → Tri M e h i → Tri M f g i → Tri M f h i → False := fun m64 p71 p73 p80 p82 p83 =>
      Tri.fork (Tri.cba (indirect (fun m13 => (Tri.fork (Tri.cab (indirect (fun m58 => (Tri.fork (Tri.cab (indirect (fun m63 => (h230 (fun p60 =>
      (Tri.fork p60.bac p82.acb (fun t => h223 t.bac) (fun t => (fun p59 => (n u v w.acb x (indirect (fun m43 => (Tri.fork p59.cab p73.bca (fun t
      => m63 t.bac) (fun t => (fun p52 => (h212 (indirect (fun m18 => (Tri.branch p80.acb u.tri (fun t => (fun p22 => (h216 (indirect (fun m25 =>
      (Tri.fork (Tri.cab (indirect (fun m7 => (Tri.fork p22.acb u.tri (fun t => m7 t.acb) (fun t => m13 t.acb))))) p71.cab (fun t => m18 t.bca)
      (fun t => m25 t.bca)))) p52)) t.cab) (fun t => m43 t.cab) (fun t => m58 t.cab)))) p59)) t.bca)))) p60)) t.bac))) m64 p83)))) p83.cab (fun t
      => h223 t.bca) (fun t => m64 t.bca))))) p83.cab (fun t => h223 t.bca) (fun t => m64 t.bca))))) p83.cab (fun t => h223 t.bca) (fun t => m64
      t.bca)
  have h232 : Tri M c f h → Tri M c e i → Tri M d h i → Tri M e f i → Tri M f g h → Tri M f g i → False := fun p60 p58 p74 p77 p81 p82 => n u
      v.acb w x (indirect (fun m45 => (Tri.fork p60.bac p82.acb (fun t => h223 t.bac) (fun t => (fun p59 => (n u v w.acb x (indirect (fun m43 =>
      (h212 (indirect (fun m18 => (Tri.fork y.bac p77.acb (fun t => m43 t.bac) (fun t => (fun p40 => (Tri.fork x.bac p74.acb (fun t => m18 t.bac)
      (fun t => (fun p17 => (Tri.fork p40.cab p81 (fun t => (fun p44 => (n u v.acb w.bac p17 p44 p58)) t.bac) (fun t => m45 t.bac))) t.bac)))
      t.bac)))) p59))) p60)) t.bac)))) p58
  have h233 : Tri M c h i → Tri M d h i → Tri M e f h → Tri M e f i → Tri M f g h → Tri M f g i → Tri M f h i → False := fun p64 p74 p76 p77 p81
      p82 p83 => Tri.fork p64.cab p77.cab (fun t => (fun p58 => (n u v.acb w x (indirect (fun m45 => (h232 (indirect (fun m60 => (Tri.fork
      (Tri.cba (indirect (fun m10 => (Tri.fork p64.bac p76.cab (fun t => (fun p57 => (Tri.branch p83 u.tri (fun t => (fun p24 => (n u v.acb w.acb
      x (indirect (fun m46 => (Tri.fork p24 u.tri (fun t => (fun p4 => (Tri.fork p4.cba p83.acb (fun t => m46 t.bac) (fun t => m45 t.bac)))
      t.acb) (fun t => m10 t.acb)))) p57)) t.cab) (fun t => m45 t.cab) (fun t => m60 t.cab))) t.bca) (fun t => m60 t.bca))))) p83.acb (fun t =>
      h223 t.bac) (fun t => m60 t.bac)))) p58 p74 p77 p81 p82))) p58)) t.bca) (fun t => h223 t.bca)
  have h234 : (¬ Tri M c h i) → Tri M e f i → Tri M e h i → Tri M f h i → False := fun m64 p77 p80 p83 => Tri.fork (Tri.cba (indirect (fun m13 =>
      (Tri.fork (Tri.cab (indirect (fun m58 => (h230 (fun p60 => (n u v w.acb x (indirect (fun m43 => (Tri.fork p60.cab p80.bca (fun t => m64
      t.bac) (fun t => (fun p57 => (Tri.fork y.bac p77.acb (fun t => m43 t.bac) (fun t => (fun p40 => (Tri.branch p80.acb u.tri (fun t => (fun
      p22 => (n u v.acb w.acb x (indirect (fun m46 => (Tri.fork (Tri.bca (indirect (fun m7 => (Tri.fork p22.acb u.tri (fun t => m7 t.acb) (fun t
      => m13 t.acb))))) p40 (fun t => m43 t.acb) (fun t => m46 t.acb)))) p57)) t.cab) (fun t => m43 t.cab) (fun t => m58 t.cab))) t.bac)))
      t.bca)))) p60)) m64 p83)))) p83.cab (fun t => h223 t.bca) (fun t => m64 t.bca))))) p83.cab (fun t => h223 t.bca) (fun t => m64 t.bca)
  have h235 : Tri M d e i → Tri M c f h → Tri M e f g → (¬ Tri M d h i) → Tri M b h i → Tri M c h i → False := fun p68 p60 p75 m74 p49 p64 =>
      h228 p60 (indirect (fun m20 => (Tri.fork p68.cab p64.cab (fun t => (fun p54 => (h224 p75 m20 (fun p23 => (h214 p23 p54)))) t.cba) (fun t =>
      m74 t.bca)))) p49 p68
  have h237 : (¬ Tri M c f h) → Tri M e f h → (¬ Tri M b f h) → Tri M c h i → Tri M f h i → False := fun m60 p76 m45 p64 p83 => Tri.fork (Tri.cba
      (indirect (fun m10 => (Tri.fork p64.bac p76.cab (fun t => (fun p57 => (Tri.branch p83 u.tri (fun t => (fun p24 => (n u v.acb w.acb x
      (indirect (fun m46 => (Tri.fork p24 u.tri (fun t => (fun p4 => (Tri.fork p4.cba p83.acb (fun t => m46 t.bac) (fun t => m45 t.bac))) t.acb)
      (fun t => m10 t.acb)))) p57)) t.cab) (fun t => m45 t.cab) (fun t => m60 t.cab))) t.bca) (fun t => m60 t.bca))))) p83.acb (fun t => h223
      t.bac) (fun t => m60 t.bac)
  have h238 : (¬ Tri M d e i) → Tri M a d e → Tri M c f g → (¬ Tri M d h i) → Tri M b h i → Tri M e h i → False := fun m68 p14 p59 m74 p49 p80 =>
      Tri.fork v.tri.bac p80.acb (fun t => m68 t.bac) (fun t => (fun p67 => (Tri.fork p80.acb p14.cab (fun t => (fun p22 => (Tri.fork p67.cab
      p49.bca (fun t => m74 t.bac) (fun t => (fun p38 => (n u v.bac w.cba p22 p38 p59)) t.cba))) t.cab) (fun t => m68 t.cab))) t.bac)
  have h239 : Tri M e f h → Tri M e f i → Tri M e g i → Tri M e h i → Tri M f g h → Tri M f g i → Tri M f h i → False := fun p76 p77 p79 p80 p81
      p82 p83 => h234 (fun p64 => (Tri.fork p64.cab p77.cab (fun t => (fun p58 => (n u v.acb w x (indirect (fun m45 => (Tri.fork y.cab p83.bca
      (fun t => (fun p49 => (h233 p64 (indirect (fun m74 => (h237 (fun p60 => (Tri.fork p60.bac p82.acb (fun t => h223 t.bac) (fun t => (fun p59
      => (n u v w.acb x (indirect (fun m43 => (h212 (indirect (fun m18 => (Tri.fork y.bac p79.acb (fun t => m43 t.bac) (fun t => (fun p41 =>
      (Tri.fork y.bac p77.acb (fun t => m43 t.bac) (fun t => (fun p40 => (Tri.fork p40.cab p81 (fun t => (fun p44 => (n u v.acb w.bac (indirect
      (fun m17 => (Tri.branch x p80.cab m18 (fun p14 => (Tri.branch x p83.cab m18 (fun p15 => (h238 (fun p68 => (Tri.fork p68.cab p64.cab (fun t
      => (fun p54 => (h214 (indirect (fun m23 => (n u v.cba w.bac (indirect (fun m24 => (Tri.fork (Tri.cab (indirect (fun m10 => (Tri.fork
      p15.cab p60.bac (fun t => m10 t.bca) (fun t => m24 t.bac))))) p81 (fun t => m23 t.bac) (fun t => m24 t.bac)))) p41 p54))) p54)) t.cba) (fun
      t => m74 t.bca))) p14 p59 m74 p49 p80)) m17)) m17))) p44 p58)) t.bac) (fun t => m45 t.bac))) t.bac))) t.bac)))) p59))) p60)) t.bac))) p76
      m45 p64 p83))) p76 p77 p81 p82 p83)) t.bac) (fun t => m45 t.bca)))) p58)) t.bca) (fun t => h223 t.bca))) p77 p80 p83
  have h240 : Tri M e f i → Tri M e g i → Tri M e h i → Tri M f g h → Tri M f g i → Tri M f h i → False := fun p77 p79 p80 p81 p82 p83 => h234
      (fun p64 => (Tri.fork p64.cab p77.cab (fun t => (fun p58 => (n u v.acb w x (indirect (fun m45 => (h239 (indirect (fun m76 => (Tri.fork
      p83.bac y.cab (fun t => m45 t.cba) (fun t => m76 t.cba)))) p77 p79 p80 p81 p82 p83))) p58)) t.bca) (fun t => h223 t.bca))) p77 p80 p83
  have h241 : Tri M c h i → Tri M e f g → Tri M d e i → (¬ Tri M c e i) → Tri M e f h → Tri M f h i → False := fun p64 p75 p68 m58 p76 p83 =>
      h205 p64 (fun p54 => (h214 (indirect (fun m23 => (h224 p75 (fun p20 => (n u v.bca w p20 (indirect (fun m45 => (Tri.fork y.cab p83.bca (fun
      t => (fun p49 => (h237 (fun p60 => (h228 p60 p20 p49 p68)) p76 m45 p64 p83)) t.bac) (fun t => m45 t.bca)))) p54)) m23))) p54)) m58 h223
  have h242 : (¬ Tri M e f i) → Tri M e h i → Tri M f g i → Tri M f h i → False := fun m77 p80 p82 p83 => Tri.fork v.tri.cba p83.acb (fun t =>
      m77 t.bac) (fun t => (fun p76 => (Tri.fork p83.acb v.tri.cab (fun t => (fun p71 => (Tri.fork p83.cab (Tri.cab (indirect (fun m58 => (h200
      p80 (fun p68 => (Tri.fork p76.bac p82.acb (fun t => m77 t.bac) (fun t => (fun p75 => (h241 (indirect (fun m64 => (h230 (fun p60 => (h231
      m64 p71 (indirect (fun m73 => (Tri.fork p60.bac p82.acb (fun t => h223 t.bac) (fun t => (fun p59 => (Tri.fork p71.acb x.bac (fun t => (fun
      p18 => (h212 p18 p59)) t.cab) (fun t => m73 t.acb))) t.bac)))) p80 p82 p83)) m64 p83))) p75 p68 m58 p76 p83)) t.bac))) m77)))) (fun t =>
      h223 t.cba) (fun t => m77 t.cba))) t.cab) (fun t => m77 t.cab))) t.bac)
  have h243 : Tri M e h i → Tri M f g h → Tri M f g i → Tri M f h i → False := fun p80 p81 p82 p83 => h242 (fun p77 => (h234 (fun p64 => (h240
      p77 (indirect (fun m79 => (Tri.fork p64.cab p77.cab (fun t => (fun p58 => (n u v.acb w x (indirect (fun m45 => (Tri.fork p83.bac y.cab (fun
      t => m45 t.cba) (fun t => (fun p76 => (h211 p81 m45 (fun p47 => (Tri.fork y.cab p83.bca (fun t => (fun p49 => (h237 (fun p60 => (h233 p64
      (indirect (fun m74 => (Tri.fork p60.bac p82.acb (fun t => h223 t.bac) (fun t => (fun p59 => (n u v w.acb x (indirect (fun m43 => (h212
      (indirect (fun m18 => (Tri.fork y.bac p77.acb (fun t => m43 t.bac) (fun t => (fun p40 => (Tri.fork p80.cab (Tri.cab (indirect (fun m48 =>
      (Tri.fork p58.bca (Tri.bac (indirect (fun m41 => (Tri.fork p40.cab p81 (fun t => (fun p44 => (n u v.acb w.bac (indirect (fun m17 =>
      (Tri.branch x p80.cab m18 (fun p14 => (Tri.branch x p83.cab m18 (fun p15 => (h238 (fun p68 => (Tri.fork p68.cab p64.cab (fun t => (fun p54
      => (Tri.branch p47 p68.cab m48 (fun t => (fun p37 => (h214 (indirect (fun m23 => (n u v.cab w.bac (indirect (fun m24 => (Tri.fork (Tri.cab
      (indirect (fun m10 => (Tri.fork p15.cab p60.bac (fun t => m10 t.bca) (fun t => m24 t.bac))))) p81 (fun t => m23 t.bac) (fun t => m24
      t.bac)))) p37 p58))) p54)) t.acb) (fun t => m41 t.acb))) t.cba) (fun t => m74 t.bca))) p14 p59 m74 p49 p80)) m17)) m17))) p44 p58)) t.bac)
      (fun t => m45 t.bac))))) (fun t => m43 t.cab) (fun t => m79 t.acb))))) (fun t => m43 t.cba) (fun t => m79 t.bca))) t.bac)))) p59))) p60))
      t.bac)))) p76 p77 p81 p82 p83)) p76 m45 p64 p83)) t.bac) (fun t => m45 t.bca))))) t.cba)))) p58)) t.bca) (fun t => h223 t.bca)))) p80 p81
      p82 p83)) p77 p80 p83)) p80 p82 p83
  have h244 : Tri M e f i → (¬ Tri M e h i) → Tri M f h i → False := fun p77 m80 p83 => Tri.fork y.cba p83.bca (fun t => m80 t.bac) (fun t =>
      (fun p76 => (Tri.fork w.tri.bca y.cab (fun t => (fun p49 => (Tri.fork p77.cab p49.cab (fun t => (fun p43 => (n u v w.acb x p43 (indirect
      (fun m60 => (h230 m60 (fun p64 => (h237 m60 p76 (fun p45 => (Tri.fork p64.cab p77.cab (fun t => (fun p58 => (n u v.acb w x p45 p58)) t.bca)
      (fun t => h223 t.bca))) p64 p83)) p83))))) t.cba) (fun t => m80 t.bca))) t.cab) (fun t => m80 t.cab))) t.bca)
  have h245 : Tri M c e h → (¬ Tri M e f i) → Tri M f h i → False := fun p57 m77 p83 => n u v.acb w.acb x (indirect (fun m46 => (Tri.branch
      p83.acb u.tri (fun t => (fun p25 => (Tri.fork p83.acb (Tri.cab (indirect (fun m31 => (Tri.branch p83.acb (indirect (fun m30 => (h216 p25
      (indirect (fun m52 => (n u v.cab w.cab p25 (indirect (fun m37 => (Tri.fork u.tri.bca y m30 (fun p33 => (h202 p33 (fun p29 => (Tri.fork
      x.bca p29.cab (fun t => m37 t.cab) (fun t => m52 t.cab))) m30 m31))))) p57)))))) (fun t => m46 t.cab) (fun t => h223 t.cab) (fun t => m77
      t.cab))))) (fun t => m46 t.cab) (fun t => h223 t.cab))) t.cab) (fun t => m46 t.cab) (fun t => h223 t.cab)))) p57
  have h246 : (¬ Tri M e h i) → Tri M f g i → Tri M f h i → False := fun m80 p82 p83 => Tri.fork w.tri.bca y.cab (fun t => (fun p49 => (h244
      (indirect (fun m77 => (Tri.fork p83.acb v.tri.cab (fun t => (fun p71 => (h245 (indirect (fun m57 => (h210 (indirect (fun m64 => (Tri.fork
      (Tri.cab (indirect (fun m63 => (Tri.fork (Tri.cba (indirect (fun m34 => (h230 (fun p60 => (Tri.fork p49.acb u.tri.bac (fun t => (fun p7 =>
      (Tri.fork p60.bac p82.acb (fun t => h223 t.bac) (fun t => (fun p59 => (h212 (indirect (fun m18 => (Tri.fork p71.acb x.bac (fun t => m18
      t.cab) (fun t => (fun p73 => (Tri.fork p7.cab p71.cab (fun t => m18 t.bca) (fun t => (fun p25 => (Tri.fork p59.cab p73.bca (fun t => m63
      t.bac) (fun t => (fun p52 => (h216 p25 p52)) t.bca))) t.bca))) t.acb)))) p59)) t.bac))) t.cab) (fun t => m34 t.acb))) m64 p83)))) p83.cab
      (fun t => h223 t.bca) (fun t => m64 t.bca))))) p83.cab (fun t => h223 t.bca) (fun t => m64 t.bca)))) m80 m57))) m77 p83)) t.cab) (fun t =>
      m77 t.cab)))) m80 p83)) t.cab) (fun t => m80 t.cab)
  have h247 : Tri M e h i → Tri M f g i → Tri M f h i → False := fun p80 p82 p83 => h242 (fun p77 => (h243 p80 (indirect (fun m81 => (h234 (fun
      p64 => (Tri.fork p64.cab p77.cab (fun t => (fun p58 => (n u v.acb w x (indirect (fun m45 => (Tri.fork p83.bac y.cab (fun t => m45 t.cba)
      (fun t => (fun p76 => (Tri.fork y.cab p83.bca (fun t => (fun p49 => (h237 (fun p60 => (Tri.fork w.tri.bac p76.cab (fun t => (fun p78 =>
      (Tri.fork p82 p76.bac (fun t => (fun p75 => (Tri.fork p60.bac p82.acb (fun t => h223 t.bac) (fun t => (fun p59 => (n u v w.acb x (indirect
      (fun m43 => (h212 (indirect (fun m18 => (Tri.fork p49.cab p77.cab (fun t => m43 t.bca) (fun t => (fun p46 => (n u v.acb w.acb x p46
      (indirect (fun m57 => (Tri.fork p58.bac p78 (fun t => (fun p56 => (n u v.acb w.bca (indirect (fun m17 => (Tri.fork x.bac (Tri.acb (indirect
      (fun m74 => (Tri.branch x p80.cab m18 (fun p14 => (h235 (indirect (fun m68 => (h238 m68 p14 p59 m74 p49 p80))) p60 p75 m74 p49 p64))
      m17)))) (fun t => m18 t.bac) (fun t => m17 t.bac)))) p46 p56)) t.bac) (fun t => m57 t.bac)))))) t.bca)))) p59))) p60)) t.bac))) t.cab)
      m81)) t.cba) (fun t => m81 t.cba))) p76 m45 p64 p83)) t.bac) (fun t => m45 t.bca))) t.cba)))) p58)) t.bca) (fun t => h223 t.bca))) p77 p80
      p83))) p82 p83)) p80 p82 p83
  have h248 : Tri M f g i → Tri M f h i → False := fun p82 p83 => h246 (fun p80 => (h247 p80 p82 p83)) p82 p83
  have h249 : (¬ Tri M a f i) → Tri M a d f → Tri M c f h → Tri M b h i → Tri M e f i → Tri M f h i → False := fun m25 p15 p60 p49 p77 p83 => n u
      v w.acb x (indirect (fun m43 => (h248 (indirect (fun m82 => (Tri.fork p49.cab p77.cab (fun t => m43 t.bca) (fun t => (fun p46 => (h207 p46
      (fun p48 => (Tri.fork y p48.acb m43 (fun p41 => (n u v w.cab (indirect (fun m18 => (Tri.branch p77.bca x (fun t => m25 t.cab) (fun t =>
      (fun p71 => (Tri.fork p83.acb (Tri.cab (indirect (fun m10 => (Tri.fork (Tri.cab (indirect (fun m7 => (Tri.fork p15.cab p60.bac (fun t =>
      m10 t.bca) (fun t => (fun p24 => (Tri.fork p49.acb u.tri.bac (fun t => m7 t.cab) (fun t => (fun p34 => (n u v.cba w.bac p24 p41 (indirect
      (fun m54 => (h226 p34 p71 m54))))) t.acb))) t.bac))))) p71.cab (fun t => m18 t.bca) (fun t => m25 t.bca))))) (fun t => m25 t.cab) (fun t =>
      h223 t.cab))) t.cab) (fun t => m82 t.acb)))) p41 p60)))) m82)) t.bca)))) p83))) p60
  have h250 : (¬ Tri M f g h) → Tri M e f i → Tri M e h i → Tri M f h i → False := fun m81 p77 p80 p83 => h234 (fun p64 => (Tri.fork p64.cab
      p77.cab (fun t => (fun p58 => (n u v.acb w x (indirect (fun m45 => (Tri.fork p83.bac y.cab (fun t => m45 t.cba) (fun t => (fun p76 => (h237
      (fun p60 => (n u v w.acb x (indirect (fun m43 => (h248 (indirect (fun m82 => (Tri.fork y.cab p83.bca (fun t => (fun p49 => (Tri.fork
      p49.cab p77.cab (fun t => m43 t.bca) (fun t => (fun p46 => (h207 p46 (fun p48 => (Tri.fork y p48.acb m43 (fun p41 => (n u v w.cab (indirect
      (fun m18 => (n u v.acb w.acb x p46 (indirect (fun m57 => (Tri.fork w.tri.bac p76.cab (fun t => (fun p78 => (Tri.fork p58.bac p78 (fun t =>
      (fun p56 => (n u v.acb w.bca (indirect (fun m17 => (Tri.fork x.bac (Tri.acb (indirect (fun m74 => (Tri.branch x p83.cab m18 (fun p15 =>
      (h249 (fun p25 => (n u v.cab w.cba p25 (indirect (fun m38 => (Tri.fork y.cab (Tri.cab (indirect (fun m70 => (Tri.fork (Tri.cab (indirect
      (fun m67 => (Tri.branch p60.bca x (fun t => (fun p24 => (Tri.fork v.tri.bac p80.acb (fun t => (fun p68 => (n u v.cba w.bac p24 p41
      (indirect (fun m54 => (Tri.fork p68.cab p64.cab (fun t => m54 t.cba) (fun t => m74 t.bca)))))) t.bac) (fun t => m67 t.bac))) t.cab) (fun t
      => m70 t.cab) (fun t => m81 t.acb))))) p49.bca (fun t => m74 t.bac) (fun t => m38 t.cba))))) (fun t => m38 t.bca) (fun t => m45 t.bca))))
      p56)) p15 p60 p49 p77 p83)) m17)))) (fun t => m18 t.bac) (fun t => m17 t.bac)))) p46 p56)) t.bac) (fun t => m57 t.bac))) t.cba) (fun t =>
      m81 t.cba))))))) p41 p60)))) m82)) t.bca))) t.bac) (fun t => m45 t.bca)))) p83))) p60)) p76 m45 p64 p83)) t.cba)))) p58)) t.bca) (fun t =>
      h223 t.bca))) p77 p80 p83
  have h251 : Tri M c d i → Tri M a d f → Tri M f g h → Tri M b e g → Tri M c f h → False := fun p54 p15 p81 p41 p60 => h214 (indirect (fun m23
      => (n u v.cba w.bac (indirect (fun m24 => (Tri.fork (Tri.cab (indirect (fun m10 => (Tri.fork p15.cab p60.bac (fun t => m10 t.bca) (fun t =>
      m24 t.bac))))) p81 (fun t => m23 t.bac) (fun t => m24 t.bac)))) p41 p54))) p54
  have h252 : Tri M e f i → Tri M e h i → Tri M f h i → False := fun p77 p80 p83 => h248 (indirect (fun m82 => (h234 (fun p64 => (Tri.fork
      p64.cab p77.cab (fun t => (fun p58 => (n u v.acb w x (indirect (fun m45 => (Tri.fork p83.bac y.cab (fun t => m45 t.cba) (fun t => (fun p76
      => (Tri.fork y.cab p83.bca (fun t => (fun p49 => (h237 (fun p60 => (n u v w.acb x (indirect (fun m43 => (Tri.fork y.bac p77.acb (fun t =>
      m43 t.bac) (fun t => (fun p40 => (Tri.fork p49.cab p77.cab (fun t => m43 t.bca) (fun t => (fun p46 => (h207 p46 (fun p48 => (Tri.fork y
      p48.acb m43 (fun p41 => (n u v w.cab (indirect (fun m18 => (h250 (fun p81 => (Tri.fork p40.cab p81 (fun t => (fun p44 => (n u v.acb w.bac
      (indirect (fun m17 => (Tri.fork x.bac (Tri.acb (indirect (fun m74 => (Tri.branch x p80.cab m18 (fun p14 => (Tri.branch x p83.cab m18 (fun
      p15 => (h249 (fun p25 => (h216 p25 (indirect (fun m52 => (h251 (indirect (fun m54 => (Tri.fork (Tri.cab (indirect (fun m68 => (Tri.fork
      v.tri.bac p80.acb (fun t => m68 t.bac) (fun t => (fun p67 => (Tri.fork p80.acb p14.cab (fun t => (fun p22 => (Tri.fork p67.cab p49.bca (fun
      t => m74 t.bac) (fun t => (fun p38 => (n u v.bca w.cab p22 p44 (indirect (fun m53 => (n u v.cab w (indirect (fun m23 => (h219 (indirect
      (fun m8 => (Tri.fork p81.bac (Tri.bac (indirect (fun m27 => (Tri.fork x (Tri.acb (indirect (fun m13 => (Tri.fork (Tri.acb (indirect (fun m7
      => (Tri.fork p22.acb u.tri (fun t => m7 t.acb) (fun t => m13 t.acb))))) x (fun t => m18 t.acb) (fun t => m27 t.acb))))) m18 (fun t => m8
      t.acb))))) (fun t => m23 t.cba) (fun t => m82 t.bac)))) m54 m52 m53))) p38 p58))))) t.cba))) t.cab) (fun t => m68 t.cab))) t.bac)))))
      p64.cab (fun t => m54 t.cba) (fun t => m74 t.bca)))) p15 p81 p41 p60))))) p15 p60 p49 p77 p83)) m17)) m17)))) (fun t => m18 t.bac) (fun t
      => m17 t.bac)))) p44 p58)) t.bac) (fun t => m45 t.bac))) p77 p80 p83))) p41 p60)))) m82)) t.bca))) t.bac)))) p60)) p76 m45 p64 p83)) t.bac)
      (fun t => m45 t.bca))) t.cba)))) p58)) t.bca) (fun t => h223 t.bca))) p77 p80 p83))) p83
  have h253 : Tri M e h i → Tri M f h i → False := fun p80 p83 => h252 (indirect (fun m77 => (Tri.fork v.tri.cba p83.acb (fun t => m77 t.bac)
      (fun t => (fun p76 => (Tri.fork p83.cab (Tri.cab (indirect (fun m58 => (h245 (indirect (fun m57 => (Tri.fork (Tri.cba (indirect (fun m30 =>
      (Tri.fork u.tri.bca y m30 (fun p33 => (Tri.fork p33.cba p80.bca (fun t => (fun p64 => (Tri.fork p64.bac p76.cab (fun t => m57 t.bca) (fun t
      => (fun p60 => (n u v w.acb x (indirect (fun m43 => (Tri.branch p80.acb u.tri (fun t => (fun p22 => (Tri.branch p80.acb (indirect (fun m31
      => (Tri.fork p80.cab (Tri.cab (indirect (fun m46 => (n u v.bac w.cab p22 (indirect (fun m37 => (h202 p33 (fun p29 => (Tri.branch p83.acb
      u.tri (fun t => (fun p25 => (Tri.fork x.bca p29.cab (fun t => m37 t.cab) (fun t => (fun p52 => (h216 p25 p52)) t.cab))) t.cab) (fun t =>
      m46 t.cab) (fun t => h223 t.cab))) m30 m31))) p60)))) (fun t => m43 t.cba) (fun t => m77 t.bca)))) (fun t => m43 t.cab) (fun t => m58
      t.cab) (fun t => m77 t.acb))) t.cab) (fun t => m43 t.cab) (fun t => m58 t.cab)))) p60)) t.bca))) t.bac) (fun t => m57 t.bca))))))) p80.acb
      (fun t => m58 t.bac) (fun t => m57 t.bac)))) m77 p83)))) (fun t => h223 t.cba) (fun t => m77 t.cba))) t.bac)))) p80 p83
  have h254 : (¬ Tri M f g i) → Tri M f h i → False := fun m82 p83 => Tri.fork p83.acb (Tri.bac (indirect (fun m59 => (h253 (indirect (fun m80 =>
      (Tri.fork w.tri.bca y.cab (fun t => (fun p49 => (h244 (indirect (fun m77 => (Tri.fork p83.acb v.tri.cab (fun t => (fun p71 => (Tri.branch
      p83.acb (indirect (fun m56 => (h245 (indirect (fun m57 => (h210 (indirect (fun m64 => (Tri.fork (Tri.cba (indirect (fun m34 => (h230 (fun
      p60 => (Tri.fork p49.acb u.tri.bac (fun t => (fun p7 => (n u v w.acb x (indirect (fun m43 => (h209 p60 m64 (fun p62 => (Tri.branch p62
      v.tri (fun t => (fun p52 => (h216 (indirect (fun m25 => (Tri.branch p83.acb u.tri (fun t => m25 t.cab) (fun t => (fun p46 => (Tri.fork
      p7.cab p71.cab (fun t => (fun p18 => (h207 p46 (fun p48 => (n u v w.cab p18 (indirect (fun m41 => (Tri.fork y p48.acb m43 m41))) p60))
      m82)) t.bca) (fun t => m25 t.bca))) t.cab) (fun t => h223 t.cab)))) p52)) t.acb) (fun t => m56 t.acb) (fun t => m59 t.acb)))))) p60))
      t.cab) (fun t => m34 t.acb))) m64 p83)))) p83.cab (fun t => h223 t.bca) (fun t => m64 t.bca)))) m80 m57))) m77 p83))) (fun t => h223 t.cab)
      (fun t => m77 t.cab) (fun t => m82 t.acb))) t.cab) (fun t => m77 t.cab)))) m80 p83)) t.cab) (fun t => m80 t.cab)))) p83)))) (fun t => h223
      t.cab) (fun t => m82 t.acb)
  have h255 : ¬ Tri M f h i := fun p83 => h248 (indirect (fun m82 => (h254 m82 p83))) p83
  have h256 : (¬ Tri M c f g) → Tri M f g i → Tri M b f i → Tri M e f g → (¬ Tri M e f h) → Tri M d h i → Tri M e g h → (¬ Tri M c h i) → False
      := fun m59 p82 p46 p75 m76 p74 p78 m64 => n u v.acb w.acb x p46 (indirect (fun m57 => (Tri.fork y.bca (Tri.bac (indirect (fun m55 => (h217
      (indirect (fun m60 => (Tri.branch (Tri.bca (indirect (fun m31 => (Tri.fork u.tri.bca p46.acb (fun p34 => (Tri.fork p34.cba p74.cab (fun t
      => (fun p54 => (h214 (indirect (fun m23 => (Tri.branch p82 u.tri (fun t => m23 t.cab) (fun t => (fun p44 => (h224 p75 (fun p20 => (n u
      v.bca w.bac (indirect (fun m21 => (n u v.bca w p20 (indirect (fun m45 => (n u v.bca w.acb p20 p46 (indirect (fun m53 => (Tri.fork (Tri.cab
      (indirect (fun m81 => (h196 (indirect (fun m33 => (Tri.fork p82.bac (Tri.bac (indirect (fun m26 => (Tri.fork y.acb u.tri.bac (fun t => (fun
      p6 => (Tri.fork p6.acb p20 (fun t => m21 t.acb) (fun t => m26 t.acb))) t.cab) (fun t => m33 t.acb))))) (fun t => m23 t.cba) (fun t => m81
      t.bac)))) m53 m57 m60)))) y.cab (fun t => m45 t.cba) (fun t => m76 t.cba))))))) p54))) p44 p54)) m23)) t.cab) (fun t => m59 t.cab)))) p54))
      t.bca) (fun t => m64 t.bca))) m31)))) p78 (fun t => m55 t.acb) m59 m60))) m64 h255)))) (fun t => m57 t.cab) (fun t => m76 t.acb))))
  have h257 : Tri M c d i → Tri M f g i → Tri M b f i → Tri M e f g → (¬ Tri M e f h) → (¬ Tri M c f h) → False := fun p54 p82 p46 p75 m76 m60 =>
      n u v.acb w.acb x p46 (indirect (fun m57 => (h214 (indirect (fun m23 => (h224 p75 (fun p20 => (n u v.bca w p20 (indirect (fun m45 => (n u
      v.bca w.acb p20 p46 (indirect (fun m53 => (Tri.fork (Tri.cab (indirect (fun m81 => (h196 (indirect (fun m33 => (Tri.fork p82.bac (Tri.bac
      (indirect (fun m26 => (Tri.fork y.acb u.tri.bac (fun t => (fun p6 => (Tri.branch p75.bca p6 (fun t => m23 t.cab) (fun t => (fun p44 =>
      (Tri.fork p6.acb p20 (fun t => (fun p21 => (n u v.bca w.bac p21 p44 p54)) t.acb) (fun t => m26 t.acb))) t.cab) m81)) t.cab) (fun t => m33
      t.acb))))) (fun t => m23 t.cba) (fun t => m81 t.bac)))) m53 m57 m60)))) y.cab (fun t => m45 t.cba) (fun t => m76 t.cba))))))) p54)) m23)))
      p54)))
  have h258 : (¬ Tri M b e i) → Tri M e f g → (¬ Tri M e h i) → (¬ Tri M c h i) → False := fun m43 p75 m80 m64 => h218 (indirect (fun m76 =>
      (Tri.fork v.tri.bca y.bac (fun t => (fun p40 => (Tri.fork w.tri.bca y.cab (fun t => (fun p49 => (h208 (fun p74 => (h197 y m80 (fun p78 =>
      (h217 (indirect (fun m60 => (Tri.fork (Tri.acb (indirect (fun m79 => (Tri.fork p49.acb p40 (fun t => m43 t.acb) (fun t => (fun p46 => (h225
      p75 m79 (fun p82 => (n u v.acb w.acb x p46 (indirect (fun m57 => (h256 (fun p59 => (h212 (indirect (fun m18 => (h257 (indirect (fun m54 =>
      (Tri.fork (Tri.cba (indirect (fun m34 => (Tri.fork u.tri.bca p49.acb m34 (fun p33 => (Tri.fork p49.acb u.tri.bac (fun t => (fun p7 => (h196
      p33 (fun p53 => (Tri.fork p7.acb x (fun t => m18 t.acb) (fun t => (fun p27 => (n u v.bca w.acb (indirect (fun m20 => (Tri.fork (Tri.cba
      (indirect (fun m66 => (Tri.fork p75.cab x.cab (fun t => m20 t.cba) (fun t => m66 t.cba))))) p27.bac (fun t => m20 t.cba) (fun t => m79
      t.bac)))) p46 p53)) t.acb))) m57 m60)) t.cab) (fun t => m34 t.acb))))))) p74.cab (fun t => m54 t.bca) (fun t => m64 t.bca)))) p82 p46 p75
      m76 m60))) p59)) p82 p46 p75 m76 p74 p78 m64))))))) t.acb))))) y.bac (fun t => m43 t.cab) (fun t => m80 t.acb)))) m64 h255)))) m80 h255))
      t.cab) (fun t => m80 t.cab))) t.cab) m76))) m80 h255
  have h259 : Tri M b f i → Tri M b e i → Tri M e f g → (¬ Tri M e f h) → Tri M b h i → Tri M d h i → (¬ Tri M c h i) → False := fun p46 p43 p75
      m76 p49 p74 m64 => h217 (indirect (fun m60 => (n u v.acb w.acb x p46 (indirect (fun m57 => (h220 p46 (fun p82 => (h257 (indirect (fun m54
      => (Tri.fork (Tri.cba (indirect (fun m34 => (Tri.fork u.tri.bca p49.acb m34 (fun p33 => (h196 p33 (fun p53 => (n u v.bca w.acb (indirect
      (fun m20 => (n u v.cba w.acb (indirect (fun m23 => (h224 p75 m20 m23))) p43 p53))) p46 p53)) m57 m60)))))) p74.cab (fun t => m54 t.bca)
      (fun t => m64 t.bca)))) p82 p46 p75 m76 m60)) h255)))))) m64 h255
  have h260 : (¬ Tri M b c i) → (¬ Tri M c e h) → (¬ Tri M f g i) → Tri M b e i → Tri M e f g → Tri M b h i → (¬ Tri M c f h) → False := fun m34
      m57 m82 p43 p75 p49 m60 => h225 p75 (fun p79 => (Tri.fork p75.cba w.tri.acb (fun t => m82 t.bac) (fun t => (fun p81 => (Tri.fork u.tri.bca
      p49.acb m34 (fun p33 => (Tri.fork p49.acb u.tri.bac (fun t => (fun p7 => (h196 p33 (fun p53 => (n u v.cba w.acb (indirect (fun m23 =>
      (Tri.fork p75.cba (Tri.bac (indirect (fun m27 => (Tri.fork p7.acb x (fun t => (fun p18 => (Tri.fork p7.cab p79.cab (fun t => (fun p22 =>
      (h212 p18 (indirect (fun m59 => (n u v.bca w.cab p22 (indirect (fun m44 => (Tri.branch p81 u.tri (fun t => m23 t.cab) (fun t => m44 t.cab)
      (fun t => m59 t.cab)))) p53))))) t.bca) (fun t => m27 t.bca))) t.acb) (fun t => m27 t.acb))))) (fun t => m23 t.cba) (fun t => m82 t.bac))))
      p43 p53)) m57 m60)) t.cab) (fun t => m34 t.acb))))) t.bac))) m82
  have h261 : Tri M c d i → Tri M b f h → Tri M e f g → False := fun p54 p45 p75 => h214 (indirect (fun m23 => (n u v.bca w (indirect (fun m20 =>
      (h224 p75 m20 m23))) p45 p54))) p54
  have h262 : (¬ Tri M e h i) → (¬ Tri M c h i) → (¬ Tri M e f i) → False := fun m80 m64 m77 => h217 (indirect (fun m60 => (h208 (fun p74 =>
      (Tri.fork w.tri.bca y.cab (fun t => (fun p49 => (h218 (indirect (fun m76 => (Tri.fork v.tri.bca y.bac (fun t => (fun p40 => (h201 m77 (fun
      p75 => (h258 (fun p43 => (h259 (indirect (fun m46 => (Tri.fork (Tri.cab (indirect (fun m82 => (Tri.branch (Tri.bca (indirect (fun m71 =>
      (Tri.fork p40.acb p49.acb m46 (fun p45 => (Tri.fork p75.cba w.tri.acb (fun t => m82 t.bac) (fun t => (fun p81 => (h227 p74 m71 (fun p70 =>
      (h261 (indirect (fun m54 => (Tri.fork (Tri.cba (indirect (fun m34 => (Tri.fork u.tri.bca p49.acb m34 (fun p33 => (Tri.fork p49.acb
      u.tri.bac (fun t => (fun p7 => (h260 m34 (fun p57 => (Tri.fork p33.cba p70.cab (fun t => (fun p53 => (n u v.cba w.acb (indirect (fun m23 =>
      (Tri.fork p75.cba (Tri.bac (indirect (fun m27 => (Tri.fork p7.acb x (fun t => (fun p18 => (h212 p18 (indirect (fun m59 => (n u v.acb w.cab
      p18 (indirect (fun m44 => (Tri.branch p81 u.tri (fun t => m23 t.cab) (fun t => m44 t.cab) (fun t => m59 t.cab)))) p57))))) t.acb) (fun t =>
      m27 t.acb))))) (fun t => m23 t.cba) (fun t => m82 t.bac)))) p43 p53)) t.bca) (fun t => m60 t.bca))) m82 p43 p75 p49 m60)) t.cab) (fun t =>
      m34 t.acb))))))) p74.cab (fun t => m54 t.bca) (fun t => m64 t.bca)))) p45 p75)))) t.bac))))))) y (fun t => m46 t.cab) (fun t => m77 t.cab)
      (fun t => h255 t.acb))))) p49.cab (fun t => m46 t.cba) (fun t => h255 t.bca)))) p43 p75 m76 p49 p74 m64)) p75 m80 m64)) m76)) t.cab) m76)))
      m80 h255)) t.cab) (fun t => m80 t.cab))) m80 h255))) m64 h255
  have h264 : Tri M a f g → Tri M c e h → Tri M b c h → Tri M b h i → (¬ Tri M d f i) → (¬ Tri M b f i) → Tri M d e i → (¬ Tri M c f h) → False
      := fun p23 p57 p33 p49 m71 m46 p68 m60 => n u v.cab w.acb p23 (indirect (fun m39 => (Tri.branch p49.acb v.tri (fun t => m39 t.acb) (fun t
      => (fun p43 => (Tri.fork p68.cab p49.cab (fun t => m39 t.cba) (fun t => (fun p74 => (n u v.cba w.acb p23 p43 (indirect (fun m53 => (h227
      p74 m71 (fun p70 => (Tri.fork p33.cba p70.cab (fun t => m53 t.bca) (fun t => m60 t.bca)))))))) t.bca))) t.acb) (fun t => m46 t.acb)))) p57
  have h265 : (¬ Tri M b c i) → Tri M b h i → (¬ Tri M d f i) → Tri M f g h → (¬ Tri M f g i) → Tri M d e i → Tri M e h i → (¬ Tri M c h i) →
      False := fun m34 p49 m71 p81 m82 p68 p80 m64 => h220 (indirect (fun m46 => (h217 (indirect (fun m60 => (Tri.fork u.tri.bca p49.acb m34 (fun
      p33 => (Tri.fork p49.acb u.tri.bac (fun t => (fun p7 => (Tri.fork p33.cba p80.bca (fun t => m64 t.bac) (fun t => (fun p57 => (h264
      (indirect (fun m23 => (Tri.fork p81.bac (Tri.bac (indirect (fun m27 => (Tri.fork p7.acb x (fun t => (fun p18 => (h212 p18 (indirect (fun
      m59 => (n u v.acb w.cab p18 (indirect (fun m44 => (Tri.branch p81 u.tri (fun t => m23 t.cab) (fun t => m44 t.cab) (fun t => m59 t.cab))))
      p57))))) t.acb) (fun t => m27 t.acb))))) (fun t => m23 t.cba) (fun t => m82 t.bac)))) p57 p33 p49 m71 m46 p68 m60)) t.bca))) t.cab) (fun t
      => m34 t.acb)))))) m64 h255))) m82 h255
  have h266 : Tri M b c i → Tri M e f h → Tri M e h i → (¬ Tri M c h i) → False := fun p34 p76 p80 m64 => h217 (indirect (fun m60 => (Tri.fork
      p34.cba p80.cab (fun t => (fun p58 => (Tri.branch p76.bca p34.cab h255 (fun t => (fun p45 => (n u v.acb w x p45 p58)) t.cab) (fun t => m60
      t.cab))) t.bca) (fun t => m64 t.bca)))) m64 h255
  have h267 : Tri M c e i → (¬ Tri M c h i) → (¬ Tri M e f i) → False := fun p58 m64 m77 => h217 (indirect (fun m60 => (h262 (fun p80 =>
      (Tri.fork v.tri.bca p80.acb m77 (fun p76 => (h203 p76 h255 (fun p81 => (h200 p80 (fun p68 => (Tri.fork (Tri.acb (indirect (fun m82 => (h220
      (indirect (fun m46 => (Tri.branch (Tri.bca (indirect (fun m71 => (h266 (indirect (fun m34 => (h265 m34 (indirect (fun m49 => (h198
      (indirect (fun m45 => (Tri.branch p81.acb u.tri (fun t => (fun p24 => (Tri.fork w.tri.bca p24.cab (fun t => (fun p28 => (h206 p58 m77 (fun
      p55 => (h213 p58 (fun p63 => (h204 p55 h223 (fun p59 => (Tri.fork p63.acb u.tri.cab (fun t => (fun p13 => (h212 (indirect (fun m18 =>
      (Tri.fork p68.cab p13.cab (fun t => m18 t.cba) (fun t => (fun p54 => (Tri.fork p28.acb x (fun t => m18 t.acb) (fun t => (fun p27 => (h214
      (indirect (fun m23 => (Tri.fork p81.bac p27.bac (fun t => m23 t.cba) (fun t => m82 t.bac)))) p54)) t.acb))) t.cba)))) p59)) t.cab) (fun t
      => m34 t.cab))) m60)) m64)))) t.cab) (fun t => h255 t.cab))) t.cab) (fun t => m45 t.cab) (fun t => m60 t.cab)))) m49 h255))) m71 p81 m82
      p68 p80 m64))) p76 p80 m64)))) y (fun t => m46 t.cab) (fun t => m77 t.cab) (fun t => h255 t.acb)))) m82 h255)))) p76.bac (fun t => m77
      t.cab) (fun t => h255 t.acb))) m77)))))) m64 m77))) m64 h255
  have h268 : (¬ Tri M a f g) → Tri M c e h → Tri M a h i → Tri M f g h → (¬ Tri M f g i) → False := fun m23 p57 p28 p81 m82 => Tri.fork p81.bac
      (Tri.bac (indirect (fun m27 => (Tri.fork p28.acb x (fun t => (fun p18 => (h212 p18 (indirect (fun m59 => (n u v.acb w.cab p18 (indirect
      (fun m44 => (Tri.branch p81 u.tri (fun t => m23 t.cab) (fun t => m44 t.cab) (fun t => m59 t.cab)))) p57))))) t.acb) (fun t => m27
      t.acb))))) (fun t => m23 t.cba) (fun t => m82 t.bac)
  have h269 : (¬ Tri M c h i) → (¬ Tri M e f i) → False := fun m64 m77 => h217 (indirect (fun m60 => (h262 (fun p80 => (Tri.fork v.tri.bca
      p80.acb m77 (fun p76 => (h200 p80 (fun p68 => (Tri.fork (Tri.acb (indirect (fun m82 => (h203 p76 h255 (fun p81 => (h220 (indirect (fun m46
      => (Tri.branch (Tri.bca (indirect (fun m71 => (h266 (indirect (fun m34 => (h265 m34 (indirect (fun m49 => (h198 (indirect (fun m45 =>
      (Tri.fork p81.cab (Tri.cab (indirect (fun m33 => (Tri.branch p81.acb u.tri (fun t => (fun p24 => (Tri.fork u.tri.bca y (fun p30 =>
      (Tri.fork w.tri.bca p24.cab (fun t => (fun p28 => (h267 (indirect (fun m58 => (Tri.fork p80.acb p30.cab (fun t => (fun p43 => (Tri.fork
      p30.cba p80.acb (fun t => m58 t.bac) (fun t => (fun p57 => (n u v.cba w.bca p24 p43 (indirect (fun m52 => (Tri.fork p57.bac p68.bca (fun t
      => m58 t.bac) (fun t => (fun p50 => (Tri.fork p50.bac x.bac (fun t => (fun p8 => (h268 (fun p23 => (h214 p23 (indirect (fun m54 => (n u
      v.cba w.acb p23 p43 (indirect (fun m53 => (h219 p8 m54 m52 m53)))))))) p57 p28 p81 m82)) t.cba) (fun t => m52 t.bac))) t.bca)))))) t.bac)))
      t.cab) (fun t => m58 t.cab)))) m64 m77)) t.cab) (fun t => h255 t.cab))) m33)) t.cab) (fun t => m45 t.cab) (fun t => m60 t.cab))))) (fun t
      => m45 t.cba) (fun t => m60 t.cba)))) m49 h255))) m71 p81 m82 p68 p80 m64))) p76 p80 m64)))) y (fun t => m46 t.cab) (fun t => m77 t.cab)
      (fun t => h255 t.acb)))) m82 h255)))))) p76.bac (fun t => m77 t.cab) (fun t => h255 t.acb))) m77)))) m64 m77))) m64 h255
  have h270 : Tri M a h i → (¬ Tri M c e i) → Tri M f g h → (¬ Tri M f g i) → (¬ Tri M e f i) → False := fun p28 m58 p81 m82 m77 => h269 (fun p64
      => (h205 p64 (fun p54 => (h214 (indirect (fun m23 => (Tri.fork p81.bac (Tri.bac (indirect (fun m27 => (h268 m23 (indirect (fun m57 =>
      (Tri.fork p28.acb x (fun t => (fun p18 => (h210 p64 (fun p80 => (Tri.fork v.tri.bca p80.acb m77 (fun p76 => (Tri.fork p76.cba p64.bca (fun
      t => h255 t.bac) (fun t => (fun p60 => (n u v w.acb x (indirect (fun m43 => (n u v w.cab p18 (indirect (fun m41 => (Tri.branch p80.acb
      u.tri (fun t => (fun p22 => (Tri.fork y.bac (Tri.acb (indirect (fun m79 => (Tri.fork v.tri.bca p22.bac (fun t => (fun p19 => (h225
      (indirect (fun m75 => (Tri.fork p81 p19.cab (fun t => m23 t.cab) (fun t => m75 t.cab)))) m79 m82)) t.cab) m77)))) (fun t => m43 t.bac) (fun
      t => m41 t.bac))) t.cab) (fun t => m43 t.cab) (fun t => m58 t.cab)))) p60))) p60)) t.cba))))) m57)) t.acb) (fun t => m27 t.acb)))) p28 p81
      m82)))) (fun t => m23 t.cba) (fun t => m82 t.bac)))) p54)) m58 h223)) m77
  have h271 : Tri M e h i → (¬ Tri M a c f) → (¬ Tri M c e i) → (¬ Tri M e f i) → False := fun p80 m10 m58 m77 => h269 (fun p64 => (Tri.fork
      v.tri.bca p80.acb m77 (fun p76 => (Tri.fork p76.cba p64.bca (fun t => h255 t.bac) (fun t => (fun p60 => (n u v w.acb x (indirect (fun m43
      => (Tri.fork p60 u.tri.cab (fun t => m10 t.cab) (fun t => (fun p31 => (Tri.branch p80.acb p31 (fun t => m43 t.cab) (fun t => m58 t.cab)
      (fun t => m77 t.acb))) t.cab)))) p60)) t.cba))))) m77
  have h272 : (¬ Tri M c e i) → Tri M f g h → (¬ Tri M f g i) → (¬ Tri M e f i) → False := fun m58 p81 m82 m77 => h269 (fun p64 => (h205 p64 (fun
      p54 => (h214 (indirect (fun m23 => (h270 (indirect (fun m28 => (Tri.fork w.tri.bca (Tri.cab (indirect (fun m24 => (Tri.fork (Tri.cab
      (indirect (fun m10 => (h271 (indirect (fun m80 => (h218 (indirect (fun m76 => (h201 m77 (fun p75 => (Tri.fork p81.cab y.cab (fun t => (fun
      p45 => (h261 p54 p45 p75)) t.cba) (fun t => m76 t.cba))) m76))) m80 h255))) m10 m58 m77)))) p81 (fun t => m23 t.bac) (fun t => m24
      t.bac))))) (fun t => m28 t.cab) (fun t => h255 t.cab)))) m58 p81 m82 m77))) p54)) m58 h223)) m77
  have h273 : (¬ Tri M a f g) → Tri M a c f → Tri M d e i → Tri M c f h → Tri M c e i → Tri M f g h → (¬ Tri M f g i) → False := fun m23 p10 p68
      p60 p58 p81 m82 => n u v w.acb x (indirect (fun m43 => (n u v.acb w x (indirect (fun m45 => (h211 p81 m45 (fun p47 => (Tri.fork p81.bac
      (Tri.bac (indirect (fun m27 => (Tri.fork p10.cab p81 (fun t => m23 t.bac) (fun t => (fun p24 => (Tri.fork w.tri.bca p24.cab (fun t => (fun
      p28 => (n u v.cab w.bac p24 (indirect (fun m37 => (Tri.fork p28.acb x (fun t => (fun p18 => (n u v w.cab p18 (indirect (fun m41 =>
      (Tri.fork y (Tri.acb (indirect (fun m48 => (Tri.branch p47 p68.cab m48 (fun t => m37 t.acb) (fun t => m41 t.acb))))) m43 m41))) p60))
      t.acb) (fun t => m27 t.acb)))) p58)) t.cab) (fun t => h255 t.cab))) t.bac))))) (fun t => m23 t.cba) (fun t => m82 t.bac)))))) p58))) p60
  have h274 : Tri M f g h → (¬ Tri M f g i) → (¬ Tri M e f i) → False := fun p81 m82 m77 => h220 (indirect (fun m46 => (Tri.branch (Tri.bca
      (indirect (fun m71 => (h269 (fun p64 => (h272 (fun p58 => (h206 p58 m77 (fun p55 => (n u v.acb w x (indirect (fun m45 => (Tri.fork p55.acb
      p64.acb h223 (fun p60 => (Tri.fork p81.cab y.cab (fun t => m45 t.cba) (fun t => (fun p76 => (n u v w.acb x (indirect (fun m43 => (h218 p76
      (fun p80 => (Tri.fork p58.bca (Tri.bac (indirect (fun m40 => (h200 p80 (fun p68 => (Tri.fork (Tri.acb (indirect (fun m31 => (Tri.fork p60
      u.tri.cab (fun t => (fun p10 => (h273 (fun p23 => (h214 p23 (indirect (fun m54 => (n u v.cab w p23 (indirect (fun m38 => (Tri.fork p68.cab
      p64.cab (fun t => m54 t.cba) (fun t => (fun p74 => (Tri.fork y.cab (Tri.cab (indirect (fun m70 => (h227 p74 m71 m70)))) (fun t => m38
      t.bca) (fun t => m45 t.bca))) t.bca)))) p58))))) p10 p68 p60 p58 p81 m82)) t.cab) (fun t => m31 t.cab))))) y (fun t => m40 t.acb) m45))
      m77)))) (fun t => m43 t.cab) (fun t => m77 t.acb))) h255))) p60)) t.cba)))))) p58)))) p81 m82 m77)) m77)))) y (fun t => m46 t.cab) (fun t
      => m77 t.cab) (fun t => h255 t.acb)))) m82 h255
  have h275 : (¬ Tri M f g i) → (¬ Tri M e f i) → False := fun m82 m77 => h274 (indirect (fun m81 => (h203 (indirect (fun m76 => (Tri.fork
      (Tri.cba (indirect (fun m75 => (h201 m77 m75 m76)))) w.tri.acb (fun t => m82 t.bac) (fun t => m81 t.bac)))) h255 m81))) m82 m77
  have h276 : Tri M e f i := indirect (fun m77 => h269 (fun p64 => (h275 (fun p82 => (Tri.fork p82.acb (Tri.bac (indirect (fun m76 => (Tri.fork
      v.tri.bca (Tri.acb (indirect (fun m80 => (Tri.fork w.tri.bca y.cab (fun t => (fun p49 => (h210 p64 m80 (fun p57 => (Tri.fork p82.cab
      p49.cab (fun t => (fun p46 => (n u v.acb w.acb x p46 p57)) t.cba) (fun t => h255 t.bca))))) t.cab) (fun t => m80 t.cab))))) m77 m76))))
      (fun t => m77 t.cab) (fun t => h255 t.acb))) m77)) m77)
  have h277 : ¬ Tri M c h i := fun p64 => Tri.fork h276.cba p64.cab (fun t => h223 t.cba) (fun t => h255 t.bca)
  have h278 : Tri M f g i := indirect (fun m82 => h199 h276 m82 h255)
  have h279 : Tri M e h i := indirect (fun m80 => h215 h276 m80 h255)
  have h280 : ¬ Tri M c f h := fun p60 => h217 p60 h277 h255
  have h281 : (¬ Tri M b f i) → Tri M c e i → (¬ Tri M e f h) → False := fun m46 p58 m76 => n u v.acb w x (indirect (fun m45 => (Tri.fork
      v.tri.bca y.bac (fun t => (fun p40 => (Tri.fork y.bca v.tri.bac (fun t => (fun p67 => (Tri.branch h276.bca (indirect (fun m33 => (Tri.fork
      h276.cba (Tri.cab (indirect (fun m34 => (h222 h276 (fun p25 => (Tri.branch p40.acb w.tri.cab m46 (fun p44 => (Tri.fork u.tri.bca y (fun p30
      => (Tri.branch u.tri.bca w.tri.cab m34 (fun p32 => (h216 p25 (indirect (fun m52 => (Tri.fork w.tri.cba p25.cab (fun t => (fun p28 => (n u
      v.acb w.bac (indirect (fun m17 => (Tri.fork x.cba p32.cab (fun t => (fun p37 => (Tri.fork p32.cba x.cab (fun t => (fun p11 => (n u v.cab
      w.cab p25 p37 (indirect (fun m57 => (Tri.fork (Tri.cba (indirect (fun m12 => (Tri.fork p30.cba p67.bac (fun t => (fun p50 => (Tri.fork p28
      p11 (fun t => m12 t.acb) (fun t => (fun p26 => (Tri.fork p50.bac x.bac (fun t => (fun p8 => (Tri.fork p26.acb p8 (fun t => m12 t.acb) (fun
      t => m17 t.acb))) t.cba) (fun t => m52 t.bac))) t.acb))) t.bca) (fun t => m57 t.bac))))) h279.bca (fun t => h277 t.bac) (fun t => m57
      t.bca)))))) t.cba) (fun t => m52 t.bca))) t.cba) (fun t => m52 t.cba)))) p44 p58)) t.cba) (fun t => h255 t.cba)))))) m33)) m33)) m45)) m46
      h223)))) (fun t => m46 t.cba) (fun t => h223 t.cba)))) (fun t => m46 t.cab) (fun t => h223 t.cab) (fun t => h255 t.acb))) t.cab) (fun t =>
      m76 t.acb))) t.cab) m76))) p58
  have h283 : (¬ Tri M c e h) → (¬ Tri M c e i) → False := fun m57 m58 => Tri.fork (Tri.cba (indirect (fun m33 => (Tri.fork (Tri.cba (indirect
      (fun m30 => (Tri.fork u.tri.bca y m30 m33)))) h279.acb (fun t => m58 t.bac) (fun t => m57 t.bac))))) h279.bca (fun t => h277 t.bac) (fun t
      => m57 t.bca)
  have h284 : Tri M c e i := indirect (fun m58 => Tri.fork (Tri.cba (indirect (fun m34 => (h283 (fun p57 => (n u v.acb w.acb x (indirect (fun m46
      => (Tri.branch h276.bca (indirect (fun m33 => (h222 h276 (fun p25 => (Tri.branch u.tri.bca w.tri.cab m34 (fun p32 => (h216 p25 (indirect
      (fun m52 => (n u v.cab w.cab p25 (indirect (fun m37 => (Tri.fork x.cba p32.cab (fun t => m37 t.cba) (fun t => m52 t.cba)))) p57))))) m33))
      m46 h223))) (fun t => m46 t.cab) (fun t => h223 t.cab) (fun t => h255 t.acb)))) p57)) m58)))) h279.cab (fun t => m58 t.bca) (fun t => h277
      t.bca))
  have h285 : ¬ Tri M b f h := fun p45 => n u v.acb w x p45 h284
  have h287 : (¬ Tri M a f g) → (¬ Tri M f g h) → False := fun m23 m81 => h203 (indirect (fun m76 => (h281 (fun p46 => (n u v.acb w.acb x p46
      (indirect (fun m57 => (Tri.fork y.bca (Tri.bac (indirect (fun m55 => (Tri.fork (Tri.bac (indirect (fun m59 => (Tri.fork (Tri.cba (indirect
      (fun m33 => (Tri.fork y.acb u.tri.bac (fun t => (fun p6 => (Tri.fork (Tri.bca (indirect (fun m24 => (Tri.fork h278.bac x.cab (fun t => m23
      t.cba) (fun t => (fun p69 => (Tri.fork h278.bac (Tri.bac (indirect (fun m26 => (Tri.branch h278 u.tri (fun t => m23 t.cab) (fun t => (fun
      p44 => (Tri.branch p6.acb p69 (fun t => (fun p17 => (n u v.acb w.bac p17 p44 h284)) t.acb) (fun t => m24 t.acb) (fun t => m26 t.acb)))
      t.cab) (fun t => m59 t.cab))))) (fun t => m23 t.cba) (fun t => m81 t.bac))) t.cba))))) h276.bca h255 (fun t => m76 t.cab))) t.cab) (fun t
      => m33 t.acb))))) h279.bca (fun t => h277 t.bac) (fun t => m57 t.bca))))) h276.bca (fun t => h223 t.bac) (fun t => m55 t.bca))))) (fun t =>
      m57 t.cab) (fun t => m76 t.acb)))))) h284 m76))) h255 m81
  have h288 : Tri M f g h := indirect (fun m81 => h203 (indirect (fun m76 => (Tri.fork y.bca v.tri.bac (fun t => (fun p67 => (Tri.fork (Tri.bca
      (indirect (fun m70 => (h281 (fun p46 => (h287 (fun p23 => (h214 p23 (indirect (fun m54 => (n u v.cab w p23 (indirect (fun m38 => (Tri.fork
      h284.cab (Tri.cab (indirect (fun m74 => (Tri.branch p67.acb p46.cab m74 (fun t => m38 t.cab) (fun t => m70 t.acb))))) (fun t => m54 t.bca)
      (fun t => h277 t.bca)))) h284))))) m81)) h284 m76)))) h276.bca h255 (fun t => m76 t.cab))) t.cab) (fun t => m76 t.acb)))) h255 m81)
  have h289 : ¬ Tri M b c h := fun p33 => Tri.fork h288.cab p33.cab (fun t => h285 t.cba) (fun t => h280 t.cba)
  have h290 : Tri M a f h := indirect (fun m24 => Tri.branch h288.acb u.tri (fun t => m24 t.cab) (fun t => h285 t.cab) (fun t => h280 t.cab))
  have h292 : Tri M e f h := indirect (fun m76 => Tri.fork h288.cab y.cab (fun t => h285 t.cba) (fun t => m76 t.cba))
  have h296 : ¬ Tri M b d g := fun p37 => n u v.cab w.bac h290 p37 h284
  have h297 : ¬ Tri M b c i := fun p34 => h266 p34 h292 h279 h277
  have h298 : ¬ Tri M b f i := fun p46 => Tri.fork h292.bca p46.bca h255 (fun t => h285 t.cab)
  have h301 : Tri M b c g := indirect (fun m32 => Tri.branch u.tri.bca w.tri.cab h297 m32 h289)
  have h302 : Tri M a f i := indirect (fun m25 => h222 h276 m25 h298 h223)
  have h303 : Tri M c d g := indirect (fun m52 => Tri.fork x.cba h301.cab (fun t => h296 t.cba) (fun t => m52 t.cba))
  exact h216 h302 h303

end Atr.Order.Three
