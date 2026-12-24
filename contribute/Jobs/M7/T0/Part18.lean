import Jobs.M7.T0.Prefix
import FastNarrow

open Langton Langton.Packed Langton.Shared
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace Langton.Cai7.T0

namespace C80

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x4400000000000000000000000000000000000 <<< 86592) |||
    (0x8c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0xa0000 <<< 87552) |||
    (0x5000000000000 <<< 87936) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (0, 4), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x100000000000000000000 <<< 88320),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨56,
    (0x120000000000002400000000000018000000 <<< 1344) |||
    (0xa00000000000008c0000000000004400000000000012 <<< 1536) |||
    (0x100000000000005000000000 <<< 1728) |||
    (0x2000000000000000000000000000000000000000000000 <<< 1920) |||
    (0x20000000000000000000000000 <<< 2112),
    (0, 4), .north⟩

theorem arrived : Flat.replay checkpoint 80 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(0, 4)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -3), (-2, 0), (-2, 1),
    (-1, -4), (-1, 1), (0, -4), (0, -2), (0, -1),
    (0, 3), (0, 4), (1, -3), (1, 2), (1, 9),
    (1, 11), (2, 0), (2, 3), (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 56) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after6509 : Walk :=
  ⟨56,
    (0x7368000000213c0cf00000001e0000600000000000000000 <<< 960) |||
    (0x363042b4000000090a4fd0000000507199780000007092 <<< 1152) |||
    (0x74000000171c382400000010fc61840000003ab667dc0000 <<< 1344) |||
    (0xd87070be0000018ec3e980000002d318c3c0000002442b4 <<< 1536) |||
    (0x90000001a45f1288000002e44edfa800000219b4c0f00000 <<< 1728) |||
    (0x5a7896e0000000445cdce00000010797d780000001cc44f7 <<< 1920) |||
    (0x1c577f800000019797f300000003e29a6c0000000 <<< 2112) |||
    (0x682f74800000027bc36100000001a0bbbf000000011e95f1 <<< 2304) |||
    (0x8917dee0000000468d083000000064ae60880000007 <<< 2496) |||
    (0x727d000000031636bc00000004d00eda00000009cfbe1400 <<< 2688) |||
    (0xcf84c000000001c7892000000002a7047000000003a <<< 2880) |||
    (0x7800000 <<< 3072),
    (15, -4), .east⟩

theorem chunk6509 :
    Flat.replay narrow 6509 = some after6509 := by decide +kernel

theorem continued : narrow.run 6509 = some after6509 :=
  (Flat.replay_agrees chunk6509)

theorem tail : BlockCert after6509.state 0 (2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 80) (0, 4) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C80
namespace C138

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x140000000000000000000 <<< 85824) |||
    (0x14000000000000000000000000000 <<< 86208) |||
    (0x5e80000000000000000000000000000000000 <<< 86592) |||
    (0x8b8000000000000000000000000000000000000000000 <<< 86976) |||
    (0x81000 <<< 87552) |||
    (0x4200000000000 <<< 87936) |||
    (0x3c0000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-3, -3), .south⟩

def toggle : Walk :=
  ⟨416,
    (0x200000000000 <<< 85440),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨40,
    (0x140000000026000000001800000000000000000000 <<< 576) |||
    (0x420000000081000000008b800000005e800000001400 <<< 768) |||
    (0x3c0000 <<< 960) |||
    (0x2000000000000000000020000000 <<< 1152),
    (-3, -3), .south⟩

theorem arrived : Flat.replay checkpoint 138 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-3, -3)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, 0), (-5, 1), (-4, 1), (-4, 2), (-3, -3),
    (-3, 0), (-3, 1), (-3, 3), (-2, -3), (-2, -2),
    (-2, -1), (-2, 0), (-2, 4), (-1, -4), (-1, 0),
    (-1, 1), (-1, 4), (0, -4), (0, -2), (0, -1),
    (0, 0), (0, 4), (1, -3), (1, 4), (1, 9),
    (1, 11), (2, 0), (2, 3), (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 40) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after3208 : Walk :=
  ⟨40,
    (0xed2d000000001e000000000c000000000000000000000000 <<< 192) |||
    (0x1f0000df8ea70000123432000038a4ca0000052689000000 <<< 384) |||
    (0x6d268200018d1b720002d9ea2a000215f91200011c92 <<< 576) |||
    (0x77b0e00000a1f49000015852b8000147426400003cac72 <<< 768) |||
    (0xfe2fe80000fd9b0000005230e00000aecec0000040adc000 <<< 960) |||
    (0x600000009b4f00000025c560000056ca9000004c80380000 <<< 1152) |||
    (0x1681e00000122c1000000a203800000331c80000055 <<< 1344) |||
    (0x6000000000c000 <<< 1536),
    (-7, -7), .north⟩

theorem chunk3208 :
    Flat.replay narrow 3208 = some after3208 := by decide +kernel

theorem continued : narrow.run 3208 = some after3208 :=
  (Flat.replay_agrees chunk3208)

theorem tail : BlockCert after3208.state 99 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 138) (-3, -3) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C138
namespace C104

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x5c00000000000000000000000000000000000 <<< 86592) |||
    (0x8c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x88000 <<< 87552) |||
    (0x4400000000000 <<< 87936) |||
    (0x300000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-2, 4), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x40000000000000000000 <<< 88320),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨44,
    (0x480000000004800000000090000000000600000000000 <<< 768) |||
    (0x110000000002200000000023000000000170000000 <<< 960) |||
    (0xd000 <<< 1152) |||
    (0x800000000000000000000080000000000 <<< 1344),
    (-2, 4), .north⟩

theorem arrived : Flat.replay checkpoint 104 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-2, 4)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -3), (-2, 0), (-2, 1),
    (-2, 3), (-2, 4), (-1, -4), (-1, 0), (-1, 1),
    (-1, 2), (0, -4), (0, -2), (0, -1), (0, 0),
    (0, 4), (1, -3), (1, 4), (1, 9), (1, 11),
    (2, 0), (2, 3), (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 44) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after2648 : Walk :=
  ⟨44,
    (0x400080000002610000000019e0000000000000000000 <<< 384) |||
    (0x50400000239484000007cb8340000071c8f800000418fb00 <<< 576) |||
    (0x20376f00000146fa6000000f73c80000005ee84000001a5 <<< 768) |||
    (0x8000021531380000230660800007289a88000072a3468000 <<< 960) |||
    (0x3e4e88000286b19f00000bb596a000058eb2e4000077407f <<< 1152) |||
    (0x30033000018e067c800030a04f1c0005b0fdefc00049 <<< 1344),
    (-14, 10), .north⟩

theorem chunk2648 :
    Flat.replay narrow 2648 = some after2648 := by decide +kernel

theorem continued : narrow.run 2648 = some after2648 :=
  (Flat.replay_agrees chunk2648)

theorem tail : BlockCert after2648.state 0 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 104) (-2, 4) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C104
namespace C449

def contact : Walk :=
  ⟨416,
    (0x6600000000000000000000000000000000000 <<< 84096) |||
    (0x930000000000000000000000000000000000000000000 <<< 84480) |||
    (0x106800 <<< 85056) |||
    (0x16080000000000 <<< 85440) |||
    (0xc90000000000000000000 <<< 85824) |||
    (0x3c000000000000000000000000000 <<< 86208) |||
    (0x280000000000000000000000000000000000 <<< 86592) |||
    (0xb00000000000000000000000000000000000000000000 <<< 86976) |||
    (0xf0a00 <<< 87552) |||
    (0xf710000000000 <<< 87936) |||
    (0xb0f800000000000000000 <<< 88320) |||
    (0x3e380000000000000000000000000 <<< 88704) |||
    (0x4f90000000000000000000000000000000000 <<< 89088) |||
    (0x66000000000000000000000000000000000000000000 <<< 89472) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (3, 6), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x8000000000000000000000000000000000000 <<< 89088),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨26,
    (0x160000001400007800006480002c10000834000126000033 <<< 192) |||
    (0xcc00067c80007c7000587c001ee2000785000 <<< 384) |||
    (0x4000000000000400 <<< 576),
    (3, 6), .east⟩

theorem arrived : Flat.replay checkpoint 449 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(3, 6)] = some toggle := by decide +kernel

def black : List Cell := [
    (-9, 4), (-9, 5), (-8, 3), (-8, 4), (-8, 5),
    (-8, 6), (-7, 2), (-7, 4), (-7, 5), (-7, 7),
    (-6, 4), (-6, 7), (-5, -4), (-5, -3), (-5, 0),
    (-5, 2), (-5, 4), (-5, 6), (-4, -5), (-4, -2),
    (-4, 3), (-4, 6), (-3, -6), (-3, -5), (-3, -4),
    (-3, 0), (-3, 3), (-3, 5), (-3, 6), (-3, 7),
    (-2, -6), (-2, -4), (-2, -1), (-2, 3), (-2, 5),
    (-2, 6), (-2, 7), (-1, -2), (-1, -1), (-1, 5),
    (-1, 6), (0, -5), (0, -1), (0, 1), (0, 2),
    (0, 3), (0, 4), (0, 5), (1, -6), (1, -3),
    (1, -1), (1, 1), (1, 2), (1, 3), (1, 4),
    (1, 5), (1, 9), (1, 11), (2, -6), (2, -3),
    (2, -2), (2, 2), (2, 3), (2, 6), (3, -5),
    (3, -2), (3, 1), (3, 2), (3, 3), (3, 4),
    (3, 6), (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 26) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after841 : Walk :=
  ⟨26,
    (0x200000480000240000060000000000000000000000000000 <<< 0) |||
    (0x5082822614a04bbaa40a1c4901b184800a14c00715000031 <<< 192) |||
    (0x3dcf2004591c05bc1d004b7d00438820106568118c760a <<< 384) |||
    (0x34000013800008533 <<< 576),
    (-5, 7), .north⟩

theorem chunk841 :
    Flat.replay narrow 841 = some after841 := by decide +kernel

theorem continued : narrow.run 841 = some after841 :=
  (Flat.replay_agrees chunk841)

theorem tail : BlockCert after841.state 0 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 449) (3, 6) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C449
namespace C342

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
    (0xc00000000000000000000000000000000000 <<< 89088) |||
    (0x60000000000000000000000000000000000000000000 <<< 89472) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-3, 5), .south⟩

def toggle : Walk :=
  ⟨416,
    (0x2000000000000000000000000000 <<< 88704),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x9300006600000000000000000000000000000000000000 <<< 0) |||
    (0x51e0009fa0008000000280003c0000c900016080010680 <<< 192) |||
    (0x2000000000002000000000000600000c00004780007340 <<< 384),
    (-3, 5), .south⟩

theorem arrived : Flat.replay checkpoint 342 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-3, 5)] = some toggle := by decide +kernel

def black : List Cell := [
    (-7, 2), (-7, 3), (-6, 3), (-6, 4), (-5, -4),
    (-5, -3), (-5, 0), (-5, 2), (-5, 3), (-5, 5),
    (-4, -5), (-4, -2), (-4, 2), (-4, 3), (-4, 4),
    (-4, 5), (-3, -6), (-3, -5), (-3, -4), (-3, 0),
    (-3, 2), (-3, 4), (-3, 5), (-3, 7), (-2, -6),
    (-2, -4), (-2, -1), (-2, 2), (-2, 5), (-2, 6),
    (-2, 7), (-1, -2), (-1, -1), (-1, 2), (-1, 6),
    (0, -5), (0, -1), (0, 2), (0, 3), (0, 4),
    (1, -6), (1, -3), (1, -1), (1, 4), (1, 9),
    (1, 11), (2, -6), (2, -3), (2, -2), (2, 3),
    (2, 4), (2, 5), (3, -5), (3, -2), (3, 1),
    (3, 2), (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after395 : Walk :=
  ⟨24,
    (0x8fd00065500003480001680000f0000060000000000000 <<< 0) |||
    (0x50a000825000df3000a050011c480133040124940165b8 <<< 192) |||
    (0x20000000000020000003c0000420000870004050007200 <<< 384),
    (-7, -4), .west⟩

theorem chunk395 :
    Flat.replay narrow 395 = some after395 := by decide +kernel

theorem continued : narrow.run 395 = some after395 :=
  (Flat.replay_agrees chunk395)

theorem tail : BlockCert after395.state 0 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 342) (-3, 5) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C342
namespace C215

def contact : Walk :=
  ⟨416,
    (0x6600000000000000000000000000000000000 <<< 84096) |||
    (0x930000000000000000000000000000000000000000000 <<< 84480) |||
    (0x106800 <<< 85056) |||
    (0x14880000000000 <<< 85440) |||
    (0xb10000000000000000000 <<< 85824) |||
    (0x34000000000000000000000000000 <<< 86208) |||
    (0x5e80000000000000000000000000000000000 <<< 86592) |||
    (0x8b8000000000000000000000000000000000000000000 <<< 86976) |||
    (0x81000 <<< 87552) |||
    (0x4200000000000 <<< 87936) |||
    (0x3c0000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (2, -1), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x40000000000000000000000000000 <<< 86208),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x9300006600000000000000000000000000000000000000 <<< 0) |||
    (0x4200008100008b80005e8000740000b100014880010680 <<< 192) |||
    (0x2000000000002000000000000000000000000000003c00 <<< 384),
    (2, -1), .east⟩

theorem arrived : Flat.replay checkpoint 215 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(2, -1)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-4, -5),
    (-4, -2), (-4, 1), (-4, 2), (-3, -6), (-3, -5),
    (-3, -4), (-3, 0), (-3, 1), (-3, 3), (-2, -6),
    (-2, -4), (-2, -1), (-2, 0), (-2, 4), (-1, -3),
    (-1, 0), (-1, 1), (-1, 4), (0, -5), (0, -2),
    (0, -1), (0, 0), (0, 4), (1, -6), (1, -2),
    (1, -1), (1, 4), (1, 9), (1, 11), (2, -6),
    (2, -3), (2, -1), (2, 0), (2, 3), (3, -5),
    (3, -2), (3, 1), (3, 2), (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after294 : Walk :=
  ⟨24,
    (0x9300006600000000000000000000000000000000000000 <<< 0) |||
    (0x217100120a0008000006280007c0000c900016080010680 <<< 192) |||
    (0x200000000000200000c000012660027f90022238021cf8 <<< 384),
    (-3, 4), .west⟩

theorem chunk294 :
    Flat.replay narrow 294 = some after294 := by decide +kernel

theorem continued : narrow.run 294 = some after294 :=
  (Flat.replay_agrees chunk294)

theorem tail : BlockCert after294.state 103 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 215) (2, -1) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C215

end Langton.Cai7.T0
