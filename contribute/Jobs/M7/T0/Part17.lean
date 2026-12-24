import Jobs.M7.T0.Prefix
import FastNarrow

open Langton Langton.Packed Langton.Shared
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace Langton.Cai7.T0

namespace C118

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x5c00000000000000000000000000000000000 <<< 86592) |||
    (0x8c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x84000 <<< 87552) |||
    (0x4200000000000 <<< 87936) |||
    (0x3c0000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-3, 1), .south⟩

def toggle : Walk :=
  ⟨416,
    (0x20000000000000000000000000000000000000000000 <<< 86976),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨46,
    (0x120000000000300000000000000000000000000000000 <<< 768) |||
    (0x470000000000b800000000009000000000024000000 <<< 960) |||
    (0x78000000000210000000001080000 <<< 1152) |||
    (0x100000000000000000000000000000000000000 <<< 1344) |||
    (0x10000000000000 <<< 1536),
    (-3, 1), .south⟩

theorem arrived : Flat.replay checkpoint 118 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-3, 1)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-3, 1), (-3, 3), (-2, -3),
    (-2, 0), (-2, 1), (-2, 2), (-2, 4), (-1, -4),
    (-1, 0), (-1, 1), (-1, 4), (0, -4), (0, -2),
    (0, -1), (0, 0), (0, 4), (1, -3), (1, 4),
    (1, 9), (1, 11), (2, 0), (2, 3), (3, 1),
    (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 46) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after6599 : Walk :=
  ⟨46,
    (0x180000000000000000000000000000000000000000000000 <<< 0) |||
    (0x43543924f000f34819e0000005a000000000030000000000 <<< 192) |||
    (0x3f519994648b0005154be2100b75a148ee4038f404781a00 <<< 384) |||
    (0x46a995c179f6efe14506f60842ebb0181adf00039c6251e7 <<< 576) |||
    (0x3c03d6ae3ce71e06e52fc108a91e920383f5f42ff2f08dd3 <<< 768) |||
    (0x13ccf5b2ee804dfb42539201ea802d94a3021c2d0c407a2e <<< 960) |||
    (0x8024e1421d8201da277a5bc808bf2b4a76a04e03651a970 <<< 1152) |||
    (0x2ce0030b9a62310016a4ebbe3c00485e64f04400aa169699 <<< 1344) |||
    (0x85080000012110a0000002adf500000036c8d4c0006195a4 <<< 1536) |||
    (0xf00000000184e60000000f23640000005a <<< 1728),
    (17, 4), .east⟩

theorem chunk6599 :
    Flat.replay narrow 6599 = some after6599 := by decide +kernel

theorem continued : narrow.run 6599 = some after6599 :=
  (Flat.replay_agrees chunk6599)

theorem tail : BlockCert after6599.state 0 (2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 118) (-3, 1) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C118
namespace C165

def contact : Walk :=
  ⟨416,
    (0x400000000000000000000000000000000000 <<< 84096) |||
    (0x50000000000000000000000000000000000000000000 <<< 84480) |||
    (0x1a800 <<< 85056) |||
    (0x2080000000000 <<< 85440) |||
    (0x110000000000000000000 <<< 85824) |||
    (0x14000000000000000000000000000 <<< 86208) |||
    (0x5e80000000000000000000000000000000000 <<< 86592) |||
    (0x8b8000000000000000000000000000000000000000000 <<< 86976) |||
    (0x81000 <<< 87552) |||
    (0x4200000000000 <<< 87936) |||
    (0x3c0000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-3, -6), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x200000000000000000000000000000000000 <<< 84096),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨34,
    (0x28000000088000000410000000d40000000a000000030 <<< 384) |||
    (0x1e000000084000000408000001170000002f4000 <<< 576) |||
    (0x4000000000000000000000000000000000 <<< 768) |||
    (0x400 <<< 960),
    (-3, -6), .west⟩

theorem arrived : Flat.replay checkpoint 165 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-3, -6)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-4, -5),
    (-4, -2), (-4, 1), (-4, 2), (-3, -6), (-3, -4),
    (-3, 0), (-3, 1), (-3, 3), (-2, -6), (-2, -5),
    (-2, -1), (-2, 0), (-2, 4), (-1, -4), (-1, 0),
    (-1, 1), (-1, 4), (0, -4), (0, -2), (0, -1),
    (0, 0), (0, 4), (1, -3), (1, 4), (1, 9),
    (1, 11), (2, 0), (2, 3), (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 34) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after3052 : Walk :=
  ⟨34,
    (0xcbe10001c69f800027c00000066000000000000000000000 <<< 0) |||
    (0x8000008c20000508100002dd040001fa4080008b9820007 <<< 192) |||
    (0x267cf8e013982a700fab0a20038d1490004f9c04000cc93 <<< 384) |||
    (0x38f0111cd5e544423c46a109e52d4441dc8391100f73f5f4 <<< 576) |||
    (0x40061c873803fecf0a01610477804202874c10359d948415 <<< 768) |||
    (0x180600000102 <<< 960),
    (1, -10), .west⟩

theorem chunk3052 :
    Flat.replay narrow 3052 = some after3052 := by decide +kernel

theorem continued : narrow.run 3052 = some after3052 :=
  (Flat.replay_agrees chunk3052)

theorem tail : BlockCert after3052.state 99 (2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 165) (-3, -6) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C165
namespace C12

def contact : Walk :=
  ⟨416,
    (0x3c000000000000000000000000000 <<< 86208) |||
    (0x3000000000000000000000000000000000000 <<< 86592) |||
    (0x1c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-2, 0), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x400000000000000000000000000000000000 <<< 86592),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨32,
    (0x1c000000340000003c000000000000000000000000000 <<< 384) |||
    (0x20000000000000002000000000000 <<< 768),
    (-2, 0), .north⟩

theorem arrived : Flat.replay checkpoint 12 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-2, 0)] = some toggle := by decide +kernel

def black : List Cell := [
    (-2, -1), (-2, 0), (-2, 1), (-1, -1), (-1, 1),
    (0, -1), (0, 0), (0, 1), (1, -1), (1, 0),
    (1, 9), (1, 11)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 32) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after2660 : Walk :=
  ⟨32,
    (0x38df000013e369000cd46500001c860000090c000006000 <<< 192) |||
    (0x1418242023453f202347ca20123216a01d5838c03e552b8 <<< 384) |||
    (0x69a1d000a2152400f10f0200bd8e220042db7200d4fb02 <<< 576) |||
    (0x10e0000010e000000ffe00000984c0001a44b8002a0ef0 <<< 768) |||
    (0x7800000084000 <<< 960),
    (2, -4), .south⟩

theorem chunk2660 :
    Flat.replay narrow 2660 = some after2660 := by decide +kernel

theorem continued : narrow.run 2660 = some after2660 :=
  (Flat.replay_agrees chunk2660)

theorem tail : BlockCert after2660.state 102 (2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 12) (-2, 0) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C12
namespace C372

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
    (0x710000000000000000000 <<< 88320) |||
    (0x46700000000000000000000000000 <<< 88704) |||
    (0xfc0000000000000000000000000000000000 <<< 89088) |||
    (0x66000000000000000000000000000000000000000000 <<< 89472) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-8, 6), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x10000000000000000000000000000000000 <<< 89088),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨36,
    (0x58200000041a00000024c000000198000000000000000 <<< 384) |||
    (0x80000027e80000020000000000a0000000f0000000324000 <<< 576) |||
    (0x1980000003f400000119c000001c4000000147 <<< 768) |||
    (0x80000000000000000080000000 <<< 960),
    (-8, 6), .north⟩

theorem arrived : Flat.replay checkpoint 372 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-8, 6)] = some toggle := by decide +kernel

def black : List Cell := [
    (-8, 5), (-8, 6), (-7, 2), (-7, 3), (-7, 5),
    (-7, 7), (-6, 3), (-6, 5), (-6, 6), (-6, 7),
    (-5, -4), (-5, -3), (-5, 0), (-5, 2), (-5, 3),
    (-5, 6), (-4, -5), (-4, -2), (-4, 2), (-4, 3),
    (-4, 4), (-4, 6), (-3, -6), (-3, -5), (-3, -4),
    (-3, 0), (-3, 2), (-3, 5), (-3, 6), (-3, 7),
    (-2, -6), (-2, -4), (-2, -1), (-2, 2), (-2, 5),
    (-2, 6), (-2, 7), (-1, -2), (-1, -1), (-1, 2),
    (-1, 6), (0, -5), (0, -1), (0, 2), (0, 3),
    (0, 4), (1, -6), (1, -3), (1, -1), (1, 4),
    (1, 9), (1, 11), (2, -6), (2, -3), (2, -2),
    (2, 3), (2, 4), (2, 5), (3, -5), (3, -2),
    (3, 1), (3, 2), (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 36) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after870 : Walk :=
  ⟨36,
    (0x58200000041a00000024c000000198000000000000000 <<< 384) |||
    (0xcc0003c39880002c037800000a5280000f0330000324060 <<< 576) |||
    (0xc46400001fa9200002d9bf0000226f480002d911c0003dd <<< 768) |||
    (0xa8e00000033a0000083a00000009280000089e80000 <<< 960) |||
    (0x600000000c000000016980000012e40 <<< 1152),
    (-7, 13), .north⟩

theorem chunk870 :
    Flat.replay narrow 870 = some after870 := by decide +kernel

theorem continued : narrow.run 870 = some after870 :=
  (Flat.replay_agrees chunk870)

theorem tail : BlockCert after870.state 0 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 372) (-8, 6) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C372
namespace C357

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
    (0x71c000000000000000000 <<< 88320) |||
    (0x46400000000000000000000000000 <<< 88704) |||
    (0xf40000000000000000000000000000000000 <<< 89088) |||
    (0x60000000000000000000000000000000000000000000 <<< 89472) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-5, 6), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x80000000000000000000000000000000000 <<< 89088),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x9300006600000000000000000000000000000000000000 <<< 0) |||
    (0x51e0009fa0008000000280003c0000c900016080010680 <<< 192) |||
    (0x2000000000002000000000000600000fc00046400071c0 <<< 384),
    (-5, 6), .east⟩

theorem arrived : Flat.replay checkpoint 357 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-5, 6)] = some toggle := by decide +kernel

def black : List Cell := [
    (-7, 2), (-7, 3), (-6, 3), (-6, 4), (-6, 5),
    (-6, 6), (-5, -4), (-5, -3), (-5, 0), (-5, 2),
    (-5, 3), (-5, 4), (-5, 6), (-4, -5), (-4, -2),
    (-4, 2), (-4, 3), (-4, 4), (-4, 6), (-3, -6),
    (-3, -5), (-3, -4), (-3, 0), (-3, 2), (-3, 5),
    (-3, 6), (-3, 7), (-2, -6), (-2, -4), (-2, -1),
    (-2, 2), (-2, 5), (-2, 6), (-2, 7), (-1, -2),
    (-1, -1), (-1, 2), (-1, 6), (0, -5), (0, -1),
    (0, 2), (0, 3), (0, 4), (1, -6), (1, -3),
    (1, -1), (1, 4), (1, 9), (1, 11), (2, -6),
    (2, -3), (2, -2), (2, 3), (2, 4), (2, 5),
    (3, -5), (3, -2), (3, 1), (3, 2), (4, -4),
    (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after416 : Walk :=
  ⟨24,
    (0x8fd00065500003480001680000f0000060000000000000 <<< 0) |||
    (0x51d000825000df3000a050011c480133040124940165b8 <<< 192) |||
    (0x2000000000002060000090000408000d880046f80071b8 <<< 384),
    (-7, -4), .west⟩

theorem chunk416 :
    Flat.replay narrow 416 = some after416 := by decide +kernel

theorem continued : narrow.run 416 = some after416 :=
  (Flat.replay_agrees chunk416)

theorem tail : BlockCert after416.state 0 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 357) (-5, 6) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C357
namespace C154

def contact : Walk :=
  ⟨416,
    (0x1a800 <<< 85056) |||
    (0x2380000000000 <<< 85440) |||
    (0x110000000000000000000 <<< 85824) |||
    (0x14000000000000000000000000000 <<< 86208) |||
    (0x5e80000000000000000000000000000000000 <<< 86592) |||
    (0x8b8000000000000000000000000000000000000000000 <<< 86976) |||
    (0x81000 <<< 87552) |||
    (0x4200000000000 <<< 87936) |||
    (0x3c0000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-3, -5), .south⟩

def toggle : Walk :=
  ⟨416,
    (0x20000000000000000000000000000000000000000000 <<< 84480),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x200000000000000000000000000000000000000000000 <<< 0) |||
    (0x4200008100008b80005e80001400001100002380001a80 <<< 192) |||
    (0x2000000000002000000000000000000000000000003c00 <<< 384),
    (-3, -5), .south⟩

theorem arrived : Flat.replay checkpoint 154 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-3, -5)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-4, -3),
    (-4, -2), (-4, 1), (-4, 2), (-3, -5), (-3, -4),
    (-3, -3), (-3, 0), (-3, 1), (-3, 3), (-2, -1),
    (-2, 0), (-2, 4), (-1, -4), (-1, 0), (-1, 1),
    (-1, 4), (0, -4), (0, -2), (0, -1), (0, 0),
    (0, 4), (1, -3), (1, 4), (1, 9), (1, 11),
    (2, 0), (2, 3), (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after319 : Walk :=
  ⟨24,
    (0x9200006600000000000000000000000000000000000000 <<< 0) |||
    (0xf71000f0a000b000000280003c0000c900016380010680 <<< 192) |||
    (0x2000000000002000003000007e6000b790008a3800b4f8 <<< 384),
    (-3, 4), .west⟩

theorem chunk319 :
    Flat.replay narrow 319 = some after319 := by decide +kernel

theorem continued : narrow.run 319 = some after319 :=
  (Flat.replay_agrees chunk319)

theorem tail : BlockCert after319.state 103 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 154) (-3, -5) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C154

end Langton.Cai7.T0
