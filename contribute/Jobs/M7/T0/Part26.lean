import Jobs.M7.T0.Prefix
import FastNarrow

open Langton Langton.Packed Langton.Shared
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace Langton.Cai7.T0

namespace C108

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x5c00000000000000000000000000000000000 <<< 86592) |||
    (0x8c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x88000 <<< 87552) |||
    (0x4800000000000 <<< 87936) |||
    (0x3c0000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-2, 2), .south⟩

def toggle : Walk :=
  ⟨416,
    (0x4000 <<< 87552),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨48,
    (0x1200000000001200000000002400000000001800000 <<< 960) |||
    (0x4800000000008c00000000008c00000000005c00000 <<< 1152) |||
    (0x3c00000 <<< 1344) |||
    (0x2000000000000000000000002000000000000000000 <<< 1536),
    (-2, 2), .south⟩

theorem arrived : Flat.replay checkpoint 108 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-2, 2)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -3), (-2, 0), (-2, 1),
    (-2, 2), (-2, 4), (-1, -4), (-1, 0), (-1, 1),
    (-1, 2), (-1, 3), (-1, 4), (0, -4), (0, -2),
    (0, -1), (0, 0), (0, 4), (1, -3), (1, 4),
    (1, 9), (1, 11), (2, 0), (2, 3), (3, 1),
    (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 48) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after5831 : Walk :=
  ⟨48,
    (0x300c0000000000180000000000000000000000000 <<< 0) |||
    (0x72000000000bf6400000000e1d200000000485a0 <<< 192) |||
    (0x3ef652000000170d610000000cb02500000001ef5a0 <<< 384) |||
    (0x20872a42720013f96dc947000c03eb0f650000002a8dc80 <<< 576) |||
    (0x25cc1a17880024b89998080022fa009b70002310e5114c0 <<< 768) |||
    (0x3cb684b5b400cc2bf87a18012dc640a030021499902900 <<< 960) |||
    (0x40913ce55c0040adfd8f080021f17aabe8002242ec4c24 <<< 1152) |||
    (0xa9d8fe992000cb35c41070042f940977d00721d3a73e0 <<< 1344) |||
    (0x2485bc80000026f9874000003fcc0b60000004add23c0c <<< 1536) |||
    (0x1e00600000002130cc00000040c07b80000044572f0000 <<< 1728),
    (-20, 3), .west⟩

theorem chunk5831 :
    Flat.replay narrow 5831 = some after5831 := by decide +kernel

theorem continued : narrow.run 5831 = some after5831 :=
  (Flat.replay_agrees chunk5831)

theorem tail : BlockCert after5831.state 0 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 108) (-2, 2) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C108
namespace C269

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
    (0x4100000000000 <<< 87936) |||
    (0x3e0000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-5, 4), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x8000000000000000000 <<< 88320),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨42,
    (0x83400000001260000000033000000000000000000 <<< 576) |||
    (0x10f0000000001400000000780000000064800000002c10 <<< 768) |||
    (0x1f400000000820000000044000000 <<< 960) |||
    (0x400000000000000000000000000000000 <<< 1152) |||
    (0x400000 <<< 1344),
    (-5, 4), .west⟩

theorem arrived : Flat.replay checkpoint 269 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-5, 4)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-5, 4),
    (-4, -5), (-4, -2), (-4, 1), (-4, 3), (-3, -6),
    (-3, -5), (-3, -4), (-3, 0), (-3, 1), (-3, 4),
    (-2, -6), (-2, -4), (-2, -1), (-2, 1), (-2, 4),
    (-1, -2), (-1, -1), (-1, 2), (-1, 4), (0, -5),
    (0, -1), (0, 4), (1, -6), (1, -3), (1, -1),
    (1, 4), (1, 9), (1, 11), (2, -6), (2, -3),
    (2, -2), (2, 3), (3, -5), (3, -2), (3, 1),
    (3, 2), (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 42) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after5567 : Walk :=
  ⟨42,
    (0x74000000cfc78000000005a0000000003000000000180000 <<< 0) |||
    (0xc8b88000003826e800000816cf00000203e14000004c1 <<< 192) |||
    (0x72b84c000133711000005ff5e40000b7b1d200003d14d300 <<< 384) |||
    (0x4800178ad82a000760f5424000668d4ad0001cb151780004 <<< 576) |||
    (0x75ecc8880005261e7a00085f2ccac0039219f87000451cc0 <<< 768) |||
    (0x50dc0031c23948001ed6a1a80007d1854380017101e52000 <<< 960) |||
    (0x40a5c8e1001f284984400426df74d002510b8f7800e898 <<< 1152) |||
    (0xf00000000042060000020132430000f88b27200020f54a04 <<< 1344),
    (-12, -2), .south⟩

theorem chunk5567 :
    Flat.replay narrow 5567 = some after5567 := by decide +kernel

theorem continued : narrow.run 5567 = some after5567 :=
  (Flat.replay_agrees chunk5567)

theorem tail : BlockCert after5567.state 103 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 269) (-5, 4) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C269
namespace C85

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x4400000000000000000000000000000000000 <<< 86592) |||
    (0x8c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0xb0000 <<< 87552) |||
    (0x6000000000000 <<< 87936) |||
    (0x300000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-1, 2), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x8000 <<< 87552),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨26,
    (0x1180000220000024000009000004800000c0000000000000 <<< 192) |||
    (0x1800000c000005c0000 <<< 384) |||
    (0x4000000000000400 <<< 576),
    (-1, 2), .west⟩

theorem arrived : Flat.replay checkpoint 85 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-1, 2)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -3), (-2, 0), (-2, 1),
    (-1, -4), (-1, 1), (-1, 2), (0, -4), (0, -2),
    (0, -1), (0, 2), (0, 4), (1, -3), (1, 2),
    (1, 3), (1, 4), (1, 9), (1, 11), (2, 0),
    (2, 3), (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 26) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after1443 : Walk :=
  ⟨26,
    (0x100b85e8038ba4804f26900c8f34001fe600003300000000 <<< 0) |||
    (0x405005d5c8029c2fc09f72e823f20f08422e411189003f52 <<< 192) |||
    (0xfc001840800c237005af24012270002b7b8003 <<< 384) |||
    (0x4000000000000400 <<< 576),
    (4, -8), .south⟩

theorem chunk1443 :
    Flat.replay narrow 1443 = some after1443 := by decide +kernel

theorem continued : narrow.run 1443 = some after1443 :=
  (Flat.replay_agrees chunk1443)

theorem tail : BlockCert after1443.state 0 (2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 85) (-1, 2) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C85
namespace C1

def contact : Walk :=
  ⟨416,
    (0x1000000000000000000000000000000000000 <<< 86592) |||
    (0x40000000000000000000000000000000000000000000 <<< 86976) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (1, 0), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x2000000000000000000000000000000000000 <<< 86592),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x400003000000000000000000000000000 <<< 192) |||
    (0x2000000000002000000000000000000000000000000000 <<< 384),
    (1, 0), .east⟩

theorem arrived : Flat.replay checkpoint 1 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(1, 0)] = some toggle := by decide +kernel

def black : List Cell := [
    (-2, 1), (0, 0), (1, 0), (1, 9), (1, 11)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after469 : Walk :=
  ⟨24,
    (0x32040000480000900000600000000000000000000000000 <<< 0) |||
    (0x1680001ef0000e88002c8400050000b9a400e214004e300 <<< 192) |||
    (0x200000000000200000000000000000000000600000f000 <<< 384),
    (1, -3), .south⟩

theorem chunk469 :
    Flat.replay narrow 469 = some after469 := by decide +kernel

theorem continued : narrow.run 469 = some after469 :=
  (Flat.replay_agrees chunk469)

theorem tail : BlockCert after469.state 0 (2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 1) (1, 0) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C1
namespace C338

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
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-3, 7), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x20000000000000000000000000000000000000000000 <<< 89472),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x9300006600000000000000000000000000000000000000 <<< 0) |||
    (0x51e0009fa0008000000280003c0000c900016080010680 <<< 192) |||
    (0x2000000000002000000000000200000a00004580007340 <<< 384),
    (-3, 7), .north⟩

theorem arrived : Flat.replay checkpoint 338 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-3, 7)] = some toggle := by decide +kernel

def black : List Cell := [
    (-7, 2), (-7, 3), (-6, 3), (-6, 4), (-5, -4),
    (-5, -3), (-5, 0), (-5, 2), (-5, 3), (-5, 5),
    (-4, -5), (-4, -2), (-4, 2), (-4, 3), (-4, 4),
    (-4, 5), (-3, -6), (-3, -5), (-3, -4), (-3, 0),
    (-3, 2), (-3, 4), (-3, 6), (-3, 7), (-2, -6),
    (-2, -4), (-2, -1), (-2, 2), (-2, 5), (-1, -2),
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

def after391 : Walk :=
  ⟨24,
    (0x8fd00065500003480001680000f0000060000000000000 <<< 0) |||
    (0x50a000825000df3000a050011c480133040124940165b8 <<< 192) |||
    (0x20000000000020000003c0000020000870004450007200 <<< 384),
    (-7, -4), .west⟩

theorem chunk391 :
    Flat.replay narrow 391 = some after391 := by decide +kernel

theorem continued : narrow.run 391 = some after391 :=
  (Flat.replay_agrees chunk391)

theorem tail : BlockCert after391.state 0 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 338) (-3, 7) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C338
namespace C189

def contact : Walk :=
  ⟨416,
    (0x6600000000000000000000000000000000000 <<< 84096) |||
    (0x330000000000000000000000000000000000000000000 <<< 84480) |||
    (0x66800 <<< 85056) |||
    (0x880000000000 <<< 85440) |||
    (0x110000000000000000000 <<< 85824) |||
    (0x14000000000000000000000000000 <<< 86208) |||
    (0x5e80000000000000000000000000000000000 <<< 86592) |||
    (0x8b8000000000000000000000000000000000000000000 <<< 86976) |||
    (0x81000 <<< 87552) |||
    (0x4200000000000 <<< 87936) |||
    (0x3c0000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (3, -4), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x80000 <<< 85056),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x3300006600000000000000000000000000000000000000 <<< 0) |||
    (0x4200008100008b80005e8000140000110000088000e680 <<< 192) |||
    (0x2000000000002000000000000000000000000000003c00 <<< 384),
    (3, -4), .east⟩

theorem arrived : Flat.replay checkpoint 189 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(3, -4)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-4, -5),
    (-4, -2), (-4, 1), (-4, 2), (-3, -6), (-3, -5),
    (-3, -4), (-3, 0), (-3, 1), (-3, 3), (-2, -6),
    (-2, -4), (-2, -1), (-2, 0), (-2, 4), (-1, -3),
    (-1, 0), (-1, 1), (-1, 4), (0, -5), (0, -2),
    (0, -1), (0, 0), (0, 4), (1, -6), (1, -5),
    (1, -4), (1, 4), (1, 9), (1, 11), (2, -6),
    (2, -4), (2, 0), (2, 3), (3, -4), (3, 1),
    (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after284 : Walk :=
  ⟨24,
    (0x3300006600000000000000000000000000000000000000 <<< 0) |||
    (0xf71000f0a000b000000280003c0000c900016080012680 <<< 192) |||
    (0x2000000000002000003000007e6000b790008a3800b4f8 <<< 384),
    (-3, 4), .west⟩

theorem chunk284 :
    Flat.replay narrow 284 = some after284 := by decide +kernel

theorem continued : narrow.run 284 = some after284 :=
  (Flat.replay_agrees chunk284)

theorem tail : BlockCert after284.state 103 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 189) (3, -4) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C189

end Langton.Cai7.T0
