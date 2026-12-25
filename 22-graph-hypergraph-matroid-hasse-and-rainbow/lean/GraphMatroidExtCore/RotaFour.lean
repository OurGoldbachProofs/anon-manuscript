namespace GraphMatroidExt

structure Four where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def pick (v : Four) : Nat → Nat
  | 0 => v.a
  | 1 => v.b
  | 2 => v.c
  | _ => v.d

def permFour : Nat → Four
  | 0 => ⟨0,1,2,3⟩
  | 1 => ⟨0,1,3,2⟩
  | 2 => ⟨0,2,1,3⟩
  | 3 => ⟨0,2,3,1⟩
  | 4 => ⟨0,3,1,2⟩
  | 5 => ⟨0,3,2,1⟩
  | 6 => ⟨1,0,2,3⟩
  | 7 => ⟨1,0,3,2⟩
  | 8 => ⟨1,2,0,3⟩
  | 9 => ⟨1,2,3,0⟩
  | 10 => ⟨1,3,0,2⟩
  | 11 => ⟨1,3,2,0⟩
  | 12 => ⟨2,0,1,3⟩
  | 13 => ⟨2,0,3,1⟩
  | 14 => ⟨2,1,0,3⟩
  | 15 => ⟨2,1,3,0⟩
  | 16 => ⟨2,3,0,1⟩
  | 17 => ⟨2,3,1,0⟩
  | 18 => ⟨3,0,1,2⟩
  | 19 => ⟨3,0,2,1⟩
  | 20 => ⟨3,1,0,2⟩
  | 21 => ⟨3,1,2,0⟩
  | 22 => ⟨3,2,0,1⟩
  | 23 => ⟨3,2,1,0⟩
  | _ => ⟨0,1,2,3⟩

def coords : Nat → Four
  | 0 => ⟨18446744073709551615,340282366920938463444927863358058659840,6277101735386680763495507056286727952638980837032266301440,115792089237316195417293883273301227089434195242432897623355228563449095127040⟩
  | 1 => ⟨411369862228566123880278864766078120783549026323861987005628415,26959535291011309494617955681309695723670668989160619180400863805440,1766820104831717179039282343530312218946480962873630338606751010353315840,115790322390251417045518407665602541580876576382886237870932034214514906890240⟩
  | 2 => ⟨26503110377046508451263672467083522053849847714726611132858224767203737615,424049766032744135220218759473336352861597563435625778125731596275259801840,6784796256523906163523500151573381645785561014970012450011705540404156829440,108556740104382498616376002425174106332568976239520199200187288646466509271040⟩
  | 3 => ⟨7719472615821079694904732333912527190217998977709370935963838933860875309329,15438945231642159389809464667825054380435997955418741871927677867721750618658,30877890463284318779618929335650108760871995910837483743855355735443501237316,61755780926568637559237858671300217521743991821674967487710711470887002474632⟩
  | _ => ⟨0,0,0,0⟩

def entry (b : Nat) (p : Four) (i j : Nat) : Nat :=
  (if b &&& (1 <<< i) == 0 then 0 else pick p j) ^^^
  (if b &&& (1 <<< j) == 0 then 0 else pick p i)

def normals (v u t : Four) (i : Nat) : Four :=
  let b := pick v (pick u i)
  let p := coords (pick t i)
  let a := entry b p 2 3
  let c := entry b p 1 3
  let d := entry b p 1 2
  let e := entry b p 0 3
  let f := entry b p 0 2
  let g := entry b p 0 1
  match i with
  | 0 => ⟨0,a,c,d⟩
  | 1 => ⟨a,0,e,f⟩
  | 2 => ⟨c,e,0,g⟩
  | _ => ⟨d,f,g,0⟩

def minorBits (a b : Four) (i j : Nat) : Nat :=
  (pick a i &&& pick b j) ^^^ (pick a j &&& pick b i)

def detBits (a b c d : Four) : Nat :=
  (minorBits a b 0 1 &&& minorBits c d 2 3) ^^^
  (minorBits a b 0 2 &&& minorBits c d 1 3) ^^^
  (minorBits a b 0 3 &&& minorBits c d 1 2) ^^^
  (minorBits a b 1 2 &&& minorBits c d 0 3) ^^^
  (minorBits a b 1 3 &&& minorBits c d 0 2) ^^^
  (minorBits a b 2 3 &&& minorBits c d 0 1)

def tensorBits (v : Four) (r : Nat) : Nat :=
  let f := normals v (permFour (r / 24)) (permFour (r % 24))
  detBits (f 0) (f 1) (f 2) (f 3)

def certify (v : Four) (l : List Nat) : Bool :=
  (l.foldl (fun z r => z ^^^ tensorBits v r) 0) ==
    detBits (coords 0) (coords 1) (coords 2) (coords 3)

set_option maxRecDepth 4000
set_option maxHeartbeats 6000000

theorem tensorCase0 : certify ⟨1,2,4,8⟩ [168, 170, 172, 176, 178, 184] = true := by decide +kernel

theorem tensorCase1 : certify ⟨1,2,4,9⟩ [169, 170, 173, 176, 178, 184, 192, 195, 196] = true := by decide +kernel

theorem tensorCase2 : certify ⟨1,2,4,11⟩ [169, 170, 172, 176, 178, 184, 192, 193, 196, 198, 204] = true := by decide +kernel

theorem tensorCase3 : certify ⟨1,2,4,15⟩ [169, 170, 171, 172, 179, 198, 201, 202, 204, 207, 208, 216, 218, 219, 222, 225, 226, 228, 229, 230, 234, 235, 236] = true := by decide +kernel

theorem tensorCase4 : certify ⟨1,2,5,9⟩ [168, 169, 170, 171, 172, 173, 176, 178, 184, 192, 193, 194, 195, 196, 197, 216, 217, 218, 219, 220, 221] = true := by decide +kernel

theorem tensorCase5 : certify ⟨1,2,5,10⟩ [168, 169, 170, 171, 172, 173, 176, 178, 184, 216, 217, 218, 219, 220, 221] = true := by decide +kernel

theorem tensorCase6 : certify ⟨1,2,5,11⟩ [168, 169, 170, 171, 172, 173, 176, 178, 184, 196, 197, 198, 201, 203, 204, 207, 209, 216, 217, 218, 219, 220, 221] = true := by decide +kernel

theorem tensorCase7 : certify ⟨1,2,5,12⟩ [168, 169, 170, 171, 172, 173, 176, 178, 184, 216, 217, 218, 219, 220, 221] = true := by decide +kernel

theorem tensorCase8 : certify ⟨1,2,5,13⟩ [144, 145, 146, 147, 148, 149, 168, 169, 170, 171, 172, 173, 176, 178, 184, 216, 217, 218, 219, 220, 221] = true := by decide +kernel

theorem tensorCase9 : certify ⟨1,2,5,14⟩ [168, 169, 170, 171, 172, 173, 176, 178, 184, 216, 217, 218, 219, 220, 221] = true := by decide +kernel

theorem tensorCase10 : certify ⟨1,2,5,15⟩ [144, 145, 146, 147, 148, 149, 168, 169, 170, 171, 172, 173, 176, 178, 184, 216, 217, 218, 219, 220, 221] = true := by decide +kernel

theorem tensorCase11 : certify ⟨1,2,7,11⟩ [168, 173, 176, 178, 179, 184, 216, 217, 218, 224, 225, 227, 229, 232, 233, 234, 235, 236] = true := by decide +kernel

theorem tensorCase12 : certify ⟨1,2,7,12⟩ [168, 173, 176, 178, 179, 184, 216, 217, 218, 224, 225, 227, 229, 232, 233, 234, 235, 236] = true := by decide +kernel

theorem tensorCase13 : certify ⟨1,2,7,13⟩ [168, 173, 176, 178, 179, 184, 216, 217, 218, 224, 225, 227, 229, 232, 233, 234, 235, 236] = true := by decide +kernel

theorem tensorCase14 : certify ⟨1,2,7,15⟩ [168, 173, 176, 178, 179, 184, 216, 217, 218, 224, 225, 227, 229, 232, 233, 234, 235, 236] = true := by decide +kernel

theorem tensorCase15 : certify ⟨1,3,5,9⟩ [168, 169, 170, 171, 172, 173, 176, 178, 184, 192, 193, 194, 195, 196, 197, 216, 217, 218, 219, 220, 221] = true := by decide +kernel

theorem tensorCase16 : certify ⟨1,3,5,10⟩ [168, 169, 170, 171, 172, 173, 176, 178, 184, 216, 217, 218, 219, 220, 221] = true := by decide +kernel

theorem tensorCase17 : certify ⟨1,3,5,11⟩ [168, 169, 170, 171, 172, 173, 176, 178, 184, 196, 197, 198, 201, 203, 204, 207, 209, 216, 217, 218, 219, 220, 221] = true := by decide +kernel

theorem tensorCase18 : certify ⟨1,3,5,14⟩ [168, 169, 170, 171, 172, 173, 176, 178, 184, 216, 217, 218, 219, 220, 221] = true := by decide +kernel

theorem tensorCase19 : certify ⟨1,3,5,15⟩ [144, 145, 146, 147, 148, 149, 168, 169, 170, 171, 172, 173, 176, 178, 184, 216, 217, 218, 219, 220, 221] = true := by decide +kernel

theorem tensorCase20 : certify ⟨1,3,6,10⟩ [176, 178, 184, 192, 193, 194, 195, 196, 197, 216, 217, 218, 219, 220, 221] = true := by decide +kernel

theorem tensorCase21 : certify ⟨1,3,6,11⟩ [176, 178, 184, 192, 193, 194, 195, 198, 201, 203, 204, 207, 209, 216, 217, 218, 219, 220, 221] = true := by decide +kernel

theorem tensorCase22 : certify ⟨1,3,6,12⟩ [176, 178, 184, 216, 217, 218, 219, 220, 221] = true := by decide +kernel

theorem tensorCase23 : certify ⟨1,3,6,13⟩ [176, 178, 184, 216, 217, 218, 219, 220, 221] = true := by decide +kernel

theorem tensorCase24 : certify ⟨1,3,6,14⟩ [144, 145, 146, 147, 148, 149, 176, 178, 184, 216, 217, 218, 219, 220, 221] = true := by decide +kernel

theorem tensorCase25 : certify ⟨1,3,6,15⟩ [144, 145, 146, 147, 148, 149, 176, 178, 184, 216, 217, 218, 219, 220, 221] = true := by decide +kernel

theorem tensorCase26 : certify ⟨1,3,7,11⟩ [168, 173, 176, 178, 179, 184, 216, 217, 218, 224, 225, 227, 229, 232, 233, 234, 235, 236] = true := by decide +kernel

theorem tensorCase27 : certify ⟨1,3,7,12⟩ [168, 173, 176, 178, 179, 184, 216, 217, 218, 224, 225, 227, 229, 232, 233, 234, 235, 236] = true := by decide +kernel

theorem tensorCase28 : certify ⟨1,3,7,13⟩ [168, 173, 176, 178, 179, 184, 216, 217, 218, 224, 225, 227, 229, 232, 233, 234, 235, 236] = true := by decide +kernel

theorem tensorCase29 : certify ⟨1,3,7,14⟩ [168, 173, 176, 178, 179, 184, 216, 217, 218, 224, 225, 227, 229, 232, 233, 234, 235, 236] = true := by decide +kernel

theorem tensorCase30 : certify ⟨1,3,7,15⟩ [168, 173, 176, 178, 179, 184, 216, 217, 218, 224, 225, 227, 229, 232, 233, 234, 235, 236] = true := by decide +kernel

theorem tensorCase31 : certify ⟨1,6,10,14⟩ [145, 146, 149, 150, 153, 154, 157, 158, 161, 162, 165, 166] = true := by decide +kernel

theorem tensorCase32 : certify ⟨1,6,10,15⟩ [145, 146, 149, 150, 153, 154, 157, 158, 161, 162, 165, 166] = true := by decide +kernel

theorem tensorCase33 : certify ⟨1,6,11,14⟩ [145, 146, 149, 150, 153, 154, 157, 158, 161, 162, 165, 166] = true := by decide +kernel

theorem tensorCase34 : certify ⟨1,6,11,15⟩ [145, 146, 149, 150, 153, 154, 157, 158, 161, 162, 165, 166] = true := by decide +kernel

theorem tensorCase35 : certify ⟨1,7,11,14⟩ [145, 146, 149, 150, 153, 154, 157, 158, 161, 162, 165, 166] = true := by decide +kernel

theorem tensorCase36 : certify ⟨1,7,11,15⟩ [145, 146, 149, 150, 153, 154, 157, 158, 161, 162, 165, 166] = true := by decide +kernel

theorem tensorCase37 : certify ⟨3,5,7,9⟩ [25, 26, 29, 30, 33, 34, 37, 38, 41, 42, 45, 46] = true := by decide +kernel

theorem tensorCase38 : certify ⟨3,5,7,10⟩ [25, 26, 29, 30, 33, 34, 37, 38, 41, 42, 45, 46] = true := by decide +kernel

theorem tensorCase39 : certify ⟨3,5,7,11⟩ [25, 26, 29, 30, 33, 34, 37, 38, 41, 42, 45, 46] = true := by decide +kernel

theorem tensorCase40 : certify ⟨3,5,7,14⟩ [25, 26, 29, 30, 33, 34, 37, 38, 41, 42, 45, 46] = true := by decide +kernel

theorem tensorCase41 : certify ⟨3,5,7,15⟩ [25, 26, 29, 30, 33, 34, 37, 38, 41, 42, 45, 46] = true := by decide +kernel

theorem tensorCase42 : certify ⟨3,5,9,14⟩ [25, 26, 29, 30, 33, 34, 37, 38, 41, 42, 45, 46] = true := by decide +kernel

theorem tensorCase43 : certify ⟨3,5,10,13⟩ [1, 2, 5, 6, 9, 10, 13, 14, 17, 18, 21, 22] = true := by decide +kernel

theorem tensorCase44 : certify ⟨3,5,11,15⟩ [1, 2, 5, 6, 9, 10, 13, 14, 17, 18, 21, 22] = true := by decide +kernel

theorem tensorCase45 : certify ⟨3,5,14,15⟩ [1, 2, 5, 6, 9, 10, 13, 14, 17, 18, 21, 22] = true := by decide +kernel

theorem tensorCase46 : certify ⟨3,7,11,13⟩ [1, 2, 5, 6, 9, 10, 13, 14, 17, 18, 21, 22] = true := by decide +kernel

theorem tensorCase47 : certify ⟨3,7,12,13⟩ [1, 2, 5, 6, 9, 10, 13, 14, 17, 18, 21, 22] = true := by decide +kernel

theorem tensorCase48 : certify ⟨3,7,13,15⟩ [1, 2, 5, 6, 9, 10, 13, 14, 17, 18, 21, 22] = true := by decide +kernel

theorem tensorCase49 : certify ⟨7,11,13,14⟩ [25, 26, 29, 30, 33, 34, 37, 38, 41, 42, 45, 46] = true := by decide +kernel

theorem tensorCase50 : certify ⟨7,11,13,15⟩ [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 24, 25, 26, 27, 28, 29, 36, 37, 38, 39, 40, 41, 72, 75, 76, 78, 81, 82, 84, 87, 88, 90, 93, 94] = true := by decide +kernel

end GraphMatroidExt
