import Jobs.M7.T0.Prefix
import FastNarrow

open Langton Langton.Packed Langton.Shared
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace Langton.Cai7.T0

namespace C11

def contact : Walk :=
  ⟨416,
    (0x38000000000000000000000000000 <<< 86208) |||
    (0x3000000000000000000000000000000000000 <<< 86592) |||
    (0x1c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-2, -1), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x4000000000000000000000000000 <<< 86208),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨84,
    (0xc00000000000000000000f0000000 <<< 3456) |||
    (0x70 <<< 3648) |||
    (0x80000000000000000000000000 <<< 4224) |||
    (0x80000000000000000000 <<< 4416),
    (-2, -1), .west⟩

theorem arrived : Flat.replay checkpoint 11 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-2, -1)] = some toggle := by decide +kernel

def black : List Cell := [
    (-2, -1), (-2, 1), (-1, -1), (-1, 1), (0, -1),
    (0, 0), (0, 1), (1, -1), (1, 0), (1, 9),
    (1, 11)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 84) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after8000 : Walk :=
  ⟨84,
    (0x7e0000000000000000000000000000000000 <<< 1920) |||
    (0x72d00000000000000101281e00000000000000081f00c000 <<< 2112) |||
    (0x124a32a4000000000000010ad1890000000000000007ca <<< 2304) |||
    (0x3833c608000000000000002596f1c00000000000 <<< 2496) |||
    (0xc00000000000001ffd3b1c00000000000003e5edb8800000 <<< 2688) |||
    (0xa7ece0400000000000003fc0070400000000000001d5f149 <<< 2880) |||
    (0x6d977a64000000000000013e24d0400000000000003 <<< 3072) |||
    (0x1e77383040000000000000ba5c7dc400000000 <<< 3264) |||
    (0xbfe000000000000000eb936a0000000000000174013fc800 <<< 3456) |||
    (0x2a4bd22000000000000001910cb2000000000000006771 <<< 3648) |||
    (0x561f05800000000000000619c32f000000000000 <<< 3840) |||
    (0x68000000000000f349728300000000000005192b68600000 <<< 4032) |||
    (0xe6e3259000000000000015ebce488000000000000bf2cd5f <<< 4224) |||
    (0x8105b2240000000000000eadfe6e20000000000001c <<< 4416) |||
    (0x41a3a4c9400000000000025147d5f400000000 <<< 4608) |||
    (0xe29200000000000042548cc4700000000000041f436e1d00 <<< 4800) |||
    (0x19f8000000000000000003e0487c0c000000000000580f5 <<< 4992),
    (-18, -13), .east⟩

theorem chunk8000 :
    Flat.replay narrow 8000 = some after8000 := by decide +kernel

def after15055 : Walk :=
  ⟨84,
    (0x7ce0000000000000000000cc0000000000000000000000 <<< 192) |||
    (0x1e81000000000000000000bb50000000000000000 <<< 384) |||
    (0xb40000000001277bc8000780000000000d7a6f000030000 <<< 576) |||
    (0x930b002a80000000002f1db87001a400000000039cbfc100 <<< 768) |||
    (0xf310b4a839c0000000000dc370e9f3c8000000000001 <<< 960) |||
    (0x30f3082d475b480000000006c1ac85746fc000000 <<< 1152) |||
    (0x7679c00000000e76581b5e067200000000496aae82be1df0 <<< 1344) |||
    (0x4ea37cabe2800000000015aa26a474c800000000bd4fd374 <<< 1536) |||
    (0x3eb24c1ca5290000000003d72c5d1140080000000037 <<< 1728) |||
    (0xa0000000000f90db3be9060000000001250a7f33f2a00000 <<< 1920) |||
    (0x36220e200000000006af5e6678920000000000fb1b2387a0 <<< 2112) |||
    (0x1754bb35f2820000000001ea18334b5820000000000772d <<< 2304) |||
    (0x1fbb3bbbdfd00000000001e3d96f973e400000000 <<< 2496) |||
    (0x98c0000000000044bd45829380000000000811ee832c7000 <<< 2688) |||
    (0xf60b7d1c00000000000035a323c68000000000000090f020 <<< 2880) |||
    (0x601b1aa4000000000000015deefcc00000000000003 <<< 3072) |||
    (0x1ed6b79940000000000000bf89842400000000 <<< 3264) |||
    (0x4aa0000000000000008b4a2c000000000000017414ac4e00 <<< 3456) |||
    (0x2a7145a00000000000000190444600000000000000676b <<< 3648) |||
    (0x56359180000000000000061d28cf000000000000 <<< 3840) |||
    (0x68000000000000f2ac728300000000000005158768600000 <<< 4032) |||
    (0xe6e32590000000000000152bce488000000000000be9b55f <<< 4224) |||
    (0x8105b2240000000000000eadfe6e20000000000001c <<< 4416) |||
    (0x41a3a4c9400000000000025147d5f400000000 <<< 4608) |||
    (0xe29200000000000042548cc4700000000000041f436e1d00 <<< 4800) |||
    (0x19f8000000000000000003e0487c0c000000000000580f5 <<< 4992),
    (-35, -29), .north⟩

theorem chunk15055 :
    Flat.replay after8000 7055 = some after15055 := by decide +kernel

theorem continued : narrow.run 15055 = some after15055 :=
  (joinAt 15055
      (Flat.replay_agrees chunk8000)
      (Flat.replay_agrees chunk15055) rfl)

theorem tail : BlockCert after15055.state 99 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 11) (-2, -1) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C11
namespace C3

def contact : Walk :=
  ⟨416,
    (0x20000000000000000000000000000 <<< 86208) |||
    (0x3000000000000000000000000000000000000 <<< 86592) |||
    (0x40000000000000000000000000000000000000000000 <<< 86976) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (0, -1), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x10000000000000000000000000000 <<< 86208),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨26,
    (0x8000018000006000000000000000000000000000000000 <<< 192) |||
    (0x4000000000000400 <<< 576),
    (0, -1), .west⟩

theorem arrived : Flat.replay checkpoint 3 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(0, -1)] = some toggle := by decide +kernel

def black : List Cell := [
    (-2, 1), (0, -1), (0, 0), (1, -1), (1, 0),
    (1, 9), (1, 11)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 26) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after1303 : Walk :=
  ⟨26,
    (0xc0e098600402002ff0400e031001204800303c000000000 <<< 0) |||
    (0xcefc0038d0c03889201b7dd80b48450264752054f36810fd <<< 192) |||
    (0x600000300000169800048c0300a3b9200c801c03057d00 <<< 384) |||
    (0x4000000000000400 <<< 576),
    (7, -7), .north⟩

theorem chunk1303 :
    Flat.replay narrow 1303 = some after1303 := by decide +kernel

theorem continued : narrow.run 1303 = some after1303 :=
  (Flat.replay_agrees chunk1303)

theorem tail : BlockCert after1303.state 103 (2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 3) (0, -1) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C3
namespace C275

def contact : Walk :=
  ⟨416,
    (0x6600000000000000000000000000000000000 <<< 84096) |||
    (0x930000000000000000000000000000000000000000000 <<< 84480) |||
    (0x106800 <<< 85056) |||
    (0x16080000000000 <<< 85440) |||
    (0xc90000000000000000000 <<< 85824) |||
    (0x3c000000000000000000000000000 <<< 86208) |||
    (0x280000000000000000000000000000000000 <<< 86592) |||
    (0x878000000000000000000000000000000000000000000 <<< 86976) |||
    (0x88000 <<< 87552) |||
    (0x4180000000000 <<< 87936) |||
    (0x3f0000000000000000000 <<< 88320) |||
    (0x1800000000000000000000000000 <<< 88704) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-6, 3), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x40000000000 <<< 87936),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x9300006600000000000000000000000000000000000000 <<< 0) |||
    (0x41c0008800008780000280003c0000c900016080010680 <<< 192) |||
    (0x2000000000002000000000000000000000000180003f00 <<< 384),
    (-6, 3), .west⟩

theorem arrived : Flat.replay checkpoint 275 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-6, 3)] = some toggle := by decide +kernel

def black : List Cell := [
    (-6, 3), (-5, -4), (-5, -3), (-5, 0), (-5, 1),
    (-5, 3), (-5, 5), (-4, -5), (-4, -2), (-4, 1),
    (-4, 3), (-4, 4), (-4, 5), (-3, -6), (-3, -5),
    (-3, -4), (-3, 0), (-3, 1), (-3, 4), (-2, -6),
    (-2, -4), (-2, -1), (-2, 1), (-2, 4), (-1, -2),
    (-1, -1), (-1, 2), (-1, 4), (0, -5), (0, -1),
    (0, 4), (1, -6), (1, -3), (1, -1), (1, 4),
    (1, 9), (1, 11), (2, -6), (2, -3), (2, -2),
    (2, 3), (3, -5), (3, -2), (3, 1), (3, 2),
    (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after646 : Walk :=
  ⟨24,
    (0x8fd00065500003480001680000f0000060000000000000 <<< 0) |||
    (0xf6c400fef400d4bc00f7bc0160940133040124940165b8 <<< 192) |||
    (0x2000000000002000003000007e0000b4f0008b8800b484 <<< 384),
    (-7, -4), .west⟩

theorem chunk646 :
    Flat.replay narrow 646 = some after646 := by decide +kernel

theorem continued : narrow.run 646 = some after646 :=
  (Flat.replay_agrees chunk646)

theorem tail : BlockCert after646.state 0 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 275) (-6, 3) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C275
namespace C339

def contact : Walk :=
  ⟨416,
    (0x6600000000000000000000000000000000000 <<< 84096) |||
    (0x930000000000000000000000000000000000000000000 <<< 84480) |||
    (0x106800 <<< 85056) |||
    (0x16080000000000 <<< 85440) |||
    (0xc90000000000000000000 <<< 85824) |||
    (0x3c000000000000000000000000000 <<< 86208) |||
    (0x280000000000000000000000000000000000 <<< 86592) |||
    (0x800000000000000000000000000000000000000000000 <<< 86976) |||
    (0x9fa00 <<< 87552) |||
    (0x51e0000000000 <<< 87936) |||
    (0x734000000000000000000 <<< 88320) |||
    (0x45800000000000000000000000000 <<< 88704) |||
    (0xa00000000000000000000000000000000000 <<< 89088) |||
    (0x20000000000000000000000000000000000000000000 <<< 89472) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-2, 7), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x40000000000000000000000000000000000000000000 <<< 89472),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨38,
    (0x4980000000cc0000000000000000000000000000000 <<< 384) |||
    (0x500000001e00000001920000000b0400000020d00 <<< 576) |||
    (0x22c0000000e6800000028f00000013f40000004000 <<< 768) |||
    (0x10000000000000000000300000000140 <<< 960) |||
    (0x100 <<< 1152),
    (-2, 7), .east⟩

theorem arrived : Flat.replay checkpoint 339 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-2, 7)] = some toggle := by decide +kernel

def black : List Cell := [
    (-7, 2), (-7, 3), (-6, 3), (-6, 4), (-5, -4),
    (-5, -3), (-5, 0), (-5, 2), (-5, 3), (-5, 5),
    (-4, -5), (-4, -2), (-4, 2), (-4, 3), (-4, 4),
    (-4, 5), (-3, -6), (-3, -5), (-3, -4), (-3, 0),
    (-3, 2), (-3, 4), (-3, 6), (-3, 7), (-2, -6),
    (-2, -4), (-2, -1), (-2, 2), (-2, 5), (-2, 7),
    (-1, -2), (-1, -1), (-1, 2), (-1, 6), (0, -5),
    (0, -1), (0, 2), (0, 3), (0, 4), (1, -6),
    (1, -3), (1, -1), (1, 4), (1, 9), (1, 11),
    (2, -6), (2, -3), (2, -2), (2, 3), (2, 4),
    (2, 5), (3, -5), (3, -2), (3, 1), (3, 2),
    (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 38) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after373 : Walk :=
  ⟨38,
    (0x4980000000cc0000000000000000000000000000000 <<< 384) |||
    (0x500000001e00000001920000000b0400000020d00 <<< 576) |||
    (0x27a0000000ec800000028f00000013f40000004000 <<< 768) |||
    (0x110600000041c40000009e080000018ae00000003b8 <<< 960) |||
    (0x4b90000000a8e0000000ce80000016400000007e20 <<< 1152) |||
    (0x6000000003000000001698 <<< 1344),
    (2, 14), .north⟩

theorem chunk373 :
    Flat.replay narrow 373 = some after373 := by decide +kernel

theorem continued : narrow.run 373 = some after373 :=
  (Flat.replay_agrees chunk373)

theorem tail : BlockCert after373.state 0 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 339) (-2, 7) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C339
namespace C314

def contact : Walk :=
  ⟨416,
    (0x6600000000000000000000000000000000000 <<< 84096) |||
    (0x930000000000000000000000000000000000000000000 <<< 84480) |||
    (0x106800 <<< 85056) |||
    (0x16080000000000 <<< 85440) |||
    (0xc90000000000000000000 <<< 85824) |||
    (0x3c000000000000000000000000000 <<< 86208) |||
    (0x280000000000000000000000000000000000 <<< 86592) |||
    (0x800000000000000000000000000000000000000000000 <<< 86976) |||
    (0x9fa00 <<< 87552) |||
    (0x51e0000000000 <<< 87936) |||
    (0x374000000000000000000 <<< 88320) |||
    (0x1800000000000000000000000000 <<< 88704) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-1, 5), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x8000000000000000000000000000 <<< 88704),
    (0, 0), .north⟩

theorem arrived : Flat.replay checkpoint 314 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-1, 5)] = some toggle := by decide +kernel

theorem continued :
    (Shared.flip contact toggle).run 0 = some (Shared.flip contact toggle) :=
  rfl

theorem tail : BlockCert (Shared.flip contact toggle).state 12 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 314) (-1, 5) :=
  branchOfReplay arrived masked continued tail

#print axioms solvedBranch

end C314

end Langton.Cai7.T0
