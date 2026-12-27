import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace K3TranscendentalBrauerAndZeroCycles
namespace Quintic

open MvPolynomial

variable {R : Type*} [CommRing R]

def form (x y z : R) : R :=
  (x^2 + x*y + y^2 + z^2) * (x^3 + x*y^2 + y^3) + z^5

def dx (x y z : R) : R :=
  (2*x+y)*(x^3+x*y^2+y^3) + (x^2+x*y+y^2+z^2)*(3*x^2+y^2)

def dy (x y z : R) : R :=
  (x+2*y)*(x^3+x*y^2+y^3) + (x^2+x*y+y^2+z^2)*(2*x*y+3*y^2)

def dz (x y z : R) : R := 2*z*(x^3+x*y^2+y^3) + 5*z^4

abbrev Poly := MvPolynomial (Fin 3) ℚ

def F : Poly := form (X 0) (X 1) (X 2)

theorem homogeneous : F.IsHomogeneous 5 := by
  have a (i : Fin 3) := isHomogeneous_X ℚ i
  have b : ((X 0 : Poly)^2+X 0*X 1+X 1^2+X 2^2).IsHomogeneous 2 :=
    (((isHomogeneous_X_pow _ _).add ((a 0).mul (a 1))).add
      (isHomogeneous_X_pow _ _)).add (isHomogeneous_X_pow _ _)
  have c : ((X 0 : Poly)^3+X 0*X 1^2+X 1^3).IsHomogeneous 3 :=
    ((isHomogeneous_X_pow _ _).add ((a 0).mul (isHomogeneous_X_pow _ _))).add
      (isHomogeneous_X_pow _ _)
  exact (b.mul c).add (isHomogeneous_X_pow _ _)

theorem partial_x : pderiv 0 F = dx (X 0) (X 1) (X 2) := by
  simp [F,form,dx]
  ring

theorem partial_y : pderiv 1 F = dy (X 0) (X 1) (X 2) := by
  simp [F,form,dy]
  ring

theorem partial_z : pderiv 2 F = dz (X 0) (X 1) (X 2) := by
  simp [F,form,dz]
  ring

def qxx (x y z : R) : R :=
  (712405512418622125)*z^6 +
  (1293579964703742750)*y^1*z^5 +
  (6137873273087071960)*y^2*z^4 +
  (-3754595719847396750)*y^3*z^3 +
  (-3632971436189473524)*y^4*z^2 +
  (-5445754755459406000)*y^5*z^1 +
  (-692818662502391040)*y^6 +
  (-3952871962054653360)*x^1*y^1*z^4 +
  (452924426101123250)*x^1*y^2*z^3 +
  (-5917597292070852276)*x^1*y^3*z^2 +
  (-7403863795640015600)*x^1*y^4*z^1 +
  (376101559644155136)*x^1*y^5 +
  (-586451792400784000)*x^2*z^4 +
  (1446218718980895200)*x^2*y^1*z^3 +
  (-775683609483390960)*x^2*y^2*z^2 +
  (-7293767364638439200)*x^2*y^3*z^1 +
  (2471878013713888032)*x^2*y^4 +
  (732379287650124850)*x^3*z^3 +
  (2652280905010215180)*x^3*y^1*z^2 +
  (-2068205471182186000)*x^3*y^2*z^1 +
  (2093302101703652928)*x^3*y^3 +
  (-1725860775340777680)*x^4*z^2 +
  (-1610803390318059168)*x^4*y^2 +
  (-2301147700454370240)*x^5*y^1 +
  (2876434625567962800)*x^6

def qxy (x y z : R) : R :=
  (-1802672184890758625)*z^6 +
  (444104140319354250)*y^1*z^5 +
  (12918498284281692680)*y^2*z^4 +
  (545623707697895750)*y^3*z^3 +
  (1790931864067854468)*y^4*z^2 +
  (8382918315730320400)*y^5*z^1 +
  (277127465000956416)*y^6 +
  (-1342251248048028000)*x^1*z^5 +
  (-17807545928053186000)*x^1*y^1*z^4 +
  (-2215677719269729050)*x^1*y^2*z^3 +
  (2629737011319184260)*x^1*y^3*z^2 +
  (3047259991272490800)*x^1*y^4*z^1 +
  (-39589637857279488)*x^1*y^5 +
  (8109841288026253040)*x^2*z^4 +
  (4486975007497521600)*x^2*y^1*z^3 +
  (3398507914106392704)*x^2*y^2*z^2 +
  (3377549284277220000)*x^2*y^3*z^1 +
  (-727459595627510592)*x^2*y^4 +
  (-3661896438250624250)*x^3*z^3 +
  (545481677675145540)*x^3*y^1*z^2 +
  (10341027355910930000)*x^3*y^2*z^1 +
  (-1722149246791657728)*x^3*y^3

def qxz (x y z : R) : R :=
  (939122208450730750)*y^2*z^4 +
  (-525178477132361100)*y^3*z^3 +
  (-7460963645263120225)*y^4*z^2 +
  (-913640090230401750)*y^5*z^1 +
  (-15511541033866395000)*y^6 +
  (721068873956303450)*x^1*y^1*z^4 +
  (627709092701075100)*x^1*y^2*z^3 +
  (8622053721420481300)*x^1*y^3*z^2 +
  (-46683517926292200)*x^1*y^4*z^1 +
  (-7342908900677286000)*x^1*y^5 +
  (-427443307451173275)*x^2*z^4 +
  (-239247479603034450)*x^2*y^1*z^3 +
  (102530615568714000)*x^2*y^3*z^1

set_option maxHeartbeats 6000000 in
theorem certificate_x (x y z : R) :
    (14382173127839814000 : R) * x^10 =
      qxx x y z * dx x y z +
      qxy x y z * dy x y z +
      qxz x y z * dz x y z := by
  unfold qxx qxy qxz dx dy dz
  ring

def qyx (x y z : R) : R :=
  (-468023558185363475)*z^6 +
  (-54218307022469100)*y^1*z^5 +
  (-1372970514959411960)*y^2*z^4 +
  (730829076430841170)*y^3*z^3 +
  (-1461798445435019160)*y^4*z^2 +
  (2537939447464760720)*y^5*z^1 +
  (909324494534388240)*y^6 +
  (953392441971724080)*x^1*y^1*z^4 +
  (-255534393630502894)*x^1*y^2*z^3 +
  (-934346800393037976)*x^1*y^3*z^2 +
  (2288244106412665552)*x^1*y^4*z^1 +
  (311768398126075968)*x^1*y^5 +
  (470388829858226720)*x^2*z^4 +
  (-550415746877129056)*x^2*y^1*z^3 +
  (-1098751254327992496)*x^2*y^2*z^2 +
  (1655808546393665824)*x^2*y^3*z^1 +
  (346409331251195520)*x^2*y^4 +
  (-232193854054432430)*x^3*z^3 +
  (-389078206209216888)*x^3*y^1*z^2 +
  (382740218966904560)*x^3*y^2*z^1 +
  (138563732500478208)*x^3*y^3

def qyy (x y z : R) : R :=
  (928951301352137215)*z^6 +
  (-196251893082326340)*y^1*z^5 +
  (-2126548547042949400)*y^2*z^4 +
  (174605800210818086)*y^3*z^3 +
  (76844801600629944)*y^4*z^2 +
  (-2163396435886617968)*y^5*z^1 +
  (441671897345274288)*y^6 +
  (134953292340861120)*x^1*z^5 +
  (3969394351946383760)*x^1*y^1*z^4 +
  (610553523395033094)*x^1*y^2*z^3 +
  (1986903825419943864)*x^1*y^3*z^2 +
  (-257892548440856976)*x^1*y^4*z^1 +
  (-1558841990630379840)*x^1*y^5 +
  (-2351944149291133600)*x^2*z^4 +
  (-963022930485273600)*x^2*y^1*z^3 +
  (-731495027707507728)*x^2*y^2*z^2 +
  (-2155199228497856160)*x^2*y^3*z^1 +
  (484973063751673728)*x^2*y^4 +
  (1160969270272162150)*x^3*z^3 +
  (1945391031046084440)*x^3*y^1*z^2 +
  (-1913701094834522800)*x^3*y^2*z^1 +
  (-692818662502391040)*x^3*y^3

def qyz (x y z : R) : R :=
  (-463766069174209634)*y^2*z^4 +
  (128594797253889624)*y^3*z^3 +
  (808781353139660207)*y^4*z^2 +
  (152516348148338748)*y^5*z^1 +
  (2870551642251784200)*y^6 +
  (-371580520540854886)*x^1*y^1*z^4 +
  (-2471218171586136)*x^1*y^2*z^3 +
  (-2833598916360124076)*x^1*y^3*z^2 +
  (171495462699615600)*x^1*y^4*z^1 +
  (-936357528945356880)*x^1*y^5 +
  (280814134911218085)*x^2*z^4 +
  (-21450332722862988)*x^2*y^1*z^3 +
  (126123579082303488)*x^2*y^3*z^1

set_option maxHeartbeats 6000000 in
theorem certificate_y (x y z : R) :
    (4027008475795147920 : R) * y^10 =
      qyx x y z * dx x y z +
      qyy x y z * dy x y z +
      qyz x y z * dz x y z := by
  unfold qyx qyy qyz dx dy dz
  ring

def qzx (x y z : R) : R :=
  (-10860977773125)*z^6 +
  (-2948288787500000)*y^1*z^5 +
  (2747413391235000)*y^2*z^4 +
  (-623926939082850)*y^3*z^3 +
  (1152941329400000)*y^4*z^2 +
  (-943275873510000)*y^5*z^1 +
  (-1282997523152576)*x^1*z^5 +
  (683970369178000)*x^1*y^1*z^4 +
  (-38471301124290)*x^1*y^2*z^3 +
  (2136511630680000)*x^1*y^3*z^2 +
  (-1119490186446000)*x^1*y^4*z^1 +
  (101167579632000)*x^2*z^4 +
  (129955807618560)*x^2*y^1*z^3 +
  (2442012292720000)*x^2*y^2*z^2 +
  (-1018942168212000)*x^2*y^3*z^1 +
  (84913731811710)*x^3*z^3 +
  (737141342280000)*x^3*y^1*z^2 +
  (-276762331170000)*x^3*y^2*z^1

def qzy (x y z : R) : R :=
  (-249197850030375)*z^6 +
  (-4455507342652576)*y^1*z^5 +
  (1370180247793000)*y^2*z^4 +
  (160886978900010)*y^3*z^3 +
  (-2702136410120000)*y^4*z^2 +
  (1207597342914000)*y^5*z^1 +
  (6147213247000000)*x^1*z^5 +
  (-2632770546018000)*x^1*y^1*z^4 +
  (-294612851439990)*x^1*y^2*z^3 +
  (-1243694418680000)*x^1*y^3*z^2 +
  (364869487638000)*x^1*y^4*z^1 +
  (-505837898160000)*x^2*z^4 +
  (708840670894560)*x^2*y^1*z^3 +
  (-415799987120000)*x^2*y^2*z^2 +
  (666513542340000)*x^2*y^3*z^1 +
  (-424568659058550)*x^3*z^3 +
  (-3685706711400000)*x^3*y^1*z^2 +
  (1383811655850000)*x^3*y^2*z^1

def qzz (x y z : R) : R :=
  (1924496284728864)*z^6 +
  (151690905572850)*y^2*z^4 +
  (2493163649200000)*y^3*z^3 +
  (-1118048585783175)*y^4*z^2 +
  (5602399695900000)*y^5*z^1 +
  (-2075717483775000)*y^6 +
  (99679140012150)*x^1*y^1*z^4 +
  (-2419324020400000)*x^1*y^2*z^3 +
  (1302201496925100)*x^1*y^3*z^2 +
  (3872987701800000)*x^1*y^4*z^1 +
  (-660803673510000)*x^1*y^5 +
  (6516586663875)*x^2*z^4 +
  (-689912026300000)*x^2*y^1*z^3 +
  (73839628800000)*x^2*y^3*z^1

set_option maxHeartbeats 6000000 in
theorem certificate_z (x y z : R) :
    (9622481423644320 : R) * z^10 =
      qzx x y z * dx x y z +
      qzy x y z * dy x y z +
      qzz x y z * dz x y z := by
  unfold qzx qzy qzz dx dy dz
  ring

def gradient : Ideal Poly := Ideal.span (Set.range fun i => pderiv i F)

theorem partial_mem (i : Fin 3) : pderiv i F ∈ gradient := Ideal.subset_span ⟨i,rfl⟩

theorem power_x : (X 0 : Poly)^10 ∈ gradient := by
  have h := certificate_x (X 0 : Poly) (X 1) (X 2)
  rw [← partial_x, ← partial_y, ← partial_z] at h
  have hh := gradient.add_mem (gradient.add_mem
    (gradient.mul_mem_left (qxx (X 0) (X 1) (X 2)) (partial_mem 0))
    (gradient.mul_mem_left (qxy (X 0) (X 1) (X 2)) (partial_mem 1)))
    (gradient.mul_mem_left (qxz (X 0) (X 1) (X 2)) (partial_mem 2))
  rw [← h] at hh
  have hmul := gradient.mul_mem_left (C ((14382173127839814000 : ℚ)⁻¹)) hh
  rw [← mul_assoc, show C ((14382173127839814000 : ℚ)⁻¹) * (14382173127839814000 : Poly) = 1 by
    rw [← map_ofNat C 14382173127839814000, ← map_mul]; norm_num,one_mul] at hmul
  exact hmul

theorem power_y : (X 1 : Poly)^10 ∈ gradient := by
  have h := certificate_y (X 0 : Poly) (X 1) (X 2)
  rw [← partial_x, ← partial_y, ← partial_z] at h
  have hh := gradient.add_mem (gradient.add_mem
    (gradient.mul_mem_left (qyx (X 0) (X 1) (X 2)) (partial_mem 0))
    (gradient.mul_mem_left (qyy (X 0) (X 1) (X 2)) (partial_mem 1)))
    (gradient.mul_mem_left (qyz (X 0) (X 1) (X 2)) (partial_mem 2))
  rw [← h] at hh
  have hmul := gradient.mul_mem_left (C ((4027008475795147920 : ℚ)⁻¹)) hh
  rw [← mul_assoc, show C ((4027008475795147920 : ℚ)⁻¹) * (4027008475795147920 : Poly) = 1 by
    rw [← map_ofNat C 4027008475795147920, ← map_mul]; norm_num,one_mul] at hmul
  exact hmul

theorem power_z : (X 2 : Poly)^10 ∈ gradient := by
  have h := certificate_z (X 0 : Poly) (X 1) (X 2)
  rw [← partial_x, ← partial_y, ← partial_z] at h
  have hh := gradient.add_mem (gradient.add_mem
    (gradient.mul_mem_left (qzx (X 0) (X 1) (X 2)) (partial_mem 0))
    (gradient.mul_mem_left (qzy (X 0) (X 1) (X 2)) (partial_mem 1)))
    (gradient.mul_mem_left (qzz (X 0) (X 1) (X 2)) (partial_mem 2))
  rw [← h] at hh
  have hmul := gradient.mul_mem_left (C ((9622481423644320 : ℚ)⁻¹)) hh
  rw [← mul_assoc, show C ((9622481423644320 : ℚ)⁻¹) * (9622481423644320 : Poly) = 1 by
    rw [← map_ofNat C 9622481423644320, ← map_mul]; norm_num,one_mul] at hmul
  exact hmul

end Quintic
end K3TranscendentalBrauerAndZeroCycles
end
