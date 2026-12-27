import BergeFulkersonAndCubicMatchingSystems.BfmCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

/-- Edge numbers 0–4 on the rim, 5–9 on the pentagram and 10–14 on the spokes.
    Each little-endian byte is one plus the two remaining edges in base 16. -/
def steps : Nat → Nat
  | 0 => 0x1c4ba5b2
  | 1 => 0x2d0cc3b1
  | 2 => 0x3e1dd4c2
  | 3 => 0x4f2ee5d3
  | 4 => 0x3f0be4a1
  | 5 => 0x7d8ba9c8
  | 6 => 0x8e9cbad9
  | 7 => 0x9f5deac6
  | 8 => 0x6e5bd7a6
  | 9 => 0x7f6ce8b7
  | 10 => 0x59860541
  | 11 => 0x6a970211
  | 12 => 0x58761322
  | 13 => 0x69872433
  | 14 => 0x7a983544
  | _ => 0

def thirdData : Nat → Nat
  | 0 => 0xfff14fffffaffbf
  | 1 => 0xff20ffffffffcfb
  | 2 => 0xf31ffffffffdfcf
  | 3 => 0x42ffffffffefdff
  | 4 => 0x3fff0ffffffeffa
  | 5 => 0xff7f8facfffffff
  | 6 => 0xf8f9fbdffffffff
  | 7 => 0x9f5ffefffcfffff
  | 8 => 0xf6ff5fffdafffff
  | 9 => 0x7ff6fffebffffff
  | 10 => 0xffffff5ff80fff4
  | 11 => 0xfffff6ff9ffff01
  | 12 => 0xfffffff5f7ff12f
  | 13 => 0xffffff6f8ff23ff
  | 14 => 0xfffff7f9ff34fff
  | _ => 0

def third (x y : Nat) : Nat := (thirdData x >>> (4 * y)) % 16

def fourPoleData : Nat → Nat
  | 0 => 0xfa400000db3000c000b0a17094600001a0749060005af04bd0300020001
  | 1 => 0x1ec4001d001c1bb51a07000018260a172816bb15ce14001300120011
  | 2 => 0x2fd5002e002d2cc1000000002937281639271826df25002400230022cc21
  | 3 => 0x3f003e3dd200003be13a4839274a3829370000003500340033dd32eb31
  | 4 => 0x4f4ee300004ca2004b4a3849063a480000094600450044ee43ac420041
  | 5 => 0x5fca5ea7005d0000005bcf5a00590058ae57005655810000537273528551
  | 6 => 0x6fb8006e0000006c6bd6006a0069bf680067db6600006483846362919261
  | 7 => 0x7f0000007d7ce77bc9007acb790078ec77007675949574735253720000
  | 8 => 0x8e8da88cda008bdc8a0089ad880087008685518463648300005581
  | 9 => 0x9f9eb99de6009c0000009abe9900980097ed9695747594000092616291
  | 10 => 0xaf04ae57ad88ac4200ab000000a98da85ea700a600a50fa400004ca200a1
  | 11 => 0xbf68be99bd0300bcbb1500ba9eb96fb800b700001bb500000db300b200b1
  | 12 => 0xcf5ace1400cdcc21cb795fca7bc900c8000000c600001ec400c300c22cc1
  | 13 => 0xdf2500dedd32dc8adb668cda00d9000000d76bd62fd500d400d33dd20000
  | 14 => 0xefee43ed96ec77eb3100ea000000e87ce79de600e500e44ee300003be1
  | _ => 0

def fourPole (x y : Nat) : Nat := (fourPoleData x >>> (16 * y)) % 65536


end Bfm
