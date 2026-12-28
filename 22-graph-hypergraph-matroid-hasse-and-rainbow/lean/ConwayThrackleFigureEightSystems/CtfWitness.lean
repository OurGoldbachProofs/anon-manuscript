import Mathlib.Data.Nat.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ConwayThrackleFigureEightSystems

namespace Decagon

def rotation : Nat := 1063225923631826743392802060498350871107137220999045633704202161438552115874084904216061472329809486760492274940673012036498832113614444228259838499460914237252151525301750963603785522399458162715684421717281938918407242892661659170740154409657935374046456426072692662389774286774980981755305234696127882863318907874958167584334256784564481754574001253249265213516031265332613611146128241454568052565070370102133541149581563513571819122666451791583681267839216518806617474810271469494895884498376544303339329006729555646901330992703252507296057676223
def startDart : Nat := 18129245853096143094884948250624
def faceNo : Nat := 75212752477199466724847022988363172709381130076904691816052987488106386918370341942716643653635433471915363197724523889291839491696559033653163580883011493363042187435193258429243834652014219698118387204388170334753125182981373576320082970557082418269801143710235009523839567319438221109815804725853598662219142030207706193472938682899513711988737586716244622328470367809072561576681851889331756266807157111386188875667757909182199670107629065993114549190953758818125251685671511247058584019239842379825979860647825518015222570391940380151500702209
def level : Nat := 18784772794457838447194777876359902915565924105097844771393218019377382565336564688318092132722201099521156839396188441603414540489156494645467337435188931248622943369657183285149558306868161024714170832496938044182971659982819330629193630550875315427266766772936195467175176040289783339106382262690400501875392079385500090511845558427832119103172103286714805883275457283861186030106014055420737898746072195342876246107964462685450352416277310843591084460411900287831539935525361774910506594979573796800079728181872568813697982000640477024653148160
def faceRoot : Nat := 22934292098943741184105589162306517695666485326787971187655093094033719415543153578913948902421531907552382278666176263264272640
def entryCode : Nat := 18924009428093716651684639774150788343775806156117583322049122826072363861547376951585220257499453692077864656857563402122697136159457123642568549182361507928941617152117981024260159737269948243096837860210228795799936424058833409805568365365778
def slots : Nat := 214255629564104368400928009781050904864237431200592022671955923336623413994371151307364086863830170802812175273403975116363663958880898745465752163631475833226499815620889773083330233110487620232612417567940186321227445380532424502019041940960157716556083916335021832150621524600221269145524716588168123601606496758654819938739362765996032

def byteAt (x i : Nat) : Nat := (x >>> (8 * i)) % 256
def rot (d : Nat) : Nat := byteAt rotation d
def start (i : Nat) : Nat := byteAt startDart i
def slot (i j : Nat) : Nat := byteAt slots (12 * i + j)

def tailV (i : Nat) : Nat := if i < 10 then i else 0
def headV (i : Nat) : Nat := if i < 10 then (i + 1) % 10 else i

def independent (i j : Nat) : Bool :=
  tailV i != tailV j && headV i != headV j &&
  tailV i != headV j && headV i != tailV j

def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && allBelow p n

def block (i : Nat) : Bool :=
  let len := if i == 0 || i == 9 then 7 else if i < 10 then 9 else 8
  start (i+1) == start i + 2 * (len+1)

def vertexCheck : Bool :=
  start 0 == 0 && start 12 == 228 && allBelow block 12 &&
  rot 0 == 191 && rot 191 == 192 && rot 192 == 210 && rot 210 == 0 &&
  rot 209 == 209 && rot 227 == 227 &&
  allBelow (fun k => let u := start (k+1); rot u == u-1 && rot (u-1) == u) 9

def pairCheck (i j : Nat) : Bool :=
  let c := slot i j
  let d := slot j i
  let x := start i + 2 * (c / 2)
  let y := start j + 2 * (d / 2)
  let pos := c % 2 == 1
  if independent i j then
    2 ≤ c && x < start (i+1) && c % 2 != d % 2 &&
    byteAt entryCode (x / 2 - i - 1) == (if pos then 14+j else 12-j) &&
    rot x == (if pos then y else y-1) && rot (x-1) == (if pos then y-1 else y)
  else c == 0

def faceCheck (i : Nat) : Bool :=
  let j := rot (i ^^^ 1)
  let c := byteAt faceNo i
  let k := byteAt level i
  let u := byteAt faceRoot (c-1)
  j < 228 && 0 < c && c ≤ 53 && byteAt faceNo j == c &&
    (if k == 0 then i == u else i != u) &&
    (j == u || byteAt level j == k+1)

def rootCheck (k : Nat) : Bool :=
  let u := byteAt faceRoot k
  u < 228 && byteAt faceNo u == k+1 && byteAt level u == 0

def positive (i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => positive i k + slot i k % 2

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
theorem decagon_certificate :
    vertexCheck = true ∧
    allBelow (fun i => allBelow (pairCheck i) 12) 12 = true ∧
    allBelow faceCheck 228 = true ∧ allBelow rootCheck 53 = true ∧
    positive 10 10 = 4 ∧ positive 11 10 = 3 ∧
    63 + 53 = 114 + 2 := by
  repeat' apply And.intro
  all_goals decide +kernel

end Decagon

def bankInterval (a b c d : Bool) : Prop :=
  (if a = b then 0 else 1 : Nat) + (if b = c then 0 else 1) +
    (if c = d then 0 else 1) + (if d = a then 0 else 1) ≤ 2

theorem four_switches (s : Bool) : ¬bankInterval s (!s) s (!s) := by
  unfold bankInterval
  cases s <;> decide

def betweenBit (a b c : Bool) := !(a ^^ b ^^ c)

theorem cyclic_bank (a b c : Bool) :
    betweenBit a b c =
    ((a && b && !c) || (b && c && !a) || (c && a && !b) || (!a && !b && !c)) := by
  cases a <;> cases b <;> cases c <;> decide

def legScore (x y : Int) (i : Bool) : Int :=
  x + y - if i then 1 else 0

theorem cut_compare (x y u v : Int) (i j : Bool) :
    (x + y - (u + v) = (if i then 1 else 0) - (if j then 1 else 0)) ↔
    legScore x y i = legScore u v j := by
  unfold legScore
  omega

theorem equal_jump {p a b : Int} (x : a = p) (y : b = p) : a - b = 0 := by omega

theorem gauss_test {i j : Nat} (p : i % 2 ≠ j % 2) (h : i < j) :
    (j - i - 1) % 2 = 0 := by omega

end ConwayThrackleFigureEightSystems
