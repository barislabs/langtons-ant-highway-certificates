import Jobs.M7.T0.Prefix
import FastNarrow

open Langton Langton.Packed Langton.Shared
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace Langton.Cai7.T0

namespace C382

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
    (0x711800000000000000000 <<< 88320) |||
    (0x46200000000000000000000000000 <<< 88704) |||
    (0xf90000000000000000000000000000000000 <<< 89088) |||
    (0x66000000000000000000000000000000000000000000 <<< 89472) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-9, 5), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x80000000000000000000000000 <<< 88704),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨64,
    (0x66000000000000000000000000000000000000000 <<< 1536) |||
    (0x160800000000000010680000000000000930000000 <<< 1728) |||
    (0x2800000000000003c00000000000000c90000000 <<< 1920) |||
    (0x51e00000000000009fa0000000000000800000000 <<< 2112) |||
    (0xf900000000000004628000000000000711800000 <<< 2304) |||
    (0x20000000000000000000000000000000066000000 <<< 2496) |||
    (0x2000000000000000000000000 <<< 2688),
    (-9, 5), .north⟩

theorem arrived : Flat.replay checkpoint 382 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-9, 5)] = some toggle := by decide +kernel

def black : List Cell := [
    (-9, 4), (-9, 5), (-8, 4), (-8, 6), (-7, 2),
    (-7, 3), (-7, 5), (-7, 7), (-6, 3), (-6, 7),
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
  Narrow.sameState (w := 416) (v := 64) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after8000 : Walk :=
  ⟨64,
    (0x21000000000000001e00000000000000000000 <<< 1344) |||
    (0x1087e662166000000f000cc108c000000000000708000 <<< 1536) |||
    (0x109cdf448610000038646e6ff9100000380e64c396d00 <<< 1728) |||
    (0x237250f8c41000002386d8fdc31000001407b68be1900 <<< 1920) |||
    (0x2120770eee000000231a1a8944c00000264080d9f3200 <<< 2112) |||
    (0x2a4ff53328000000394884c1c000000026ff3d5990000 <<< 2304) |||
    (0x179f89b3400000001d6f5da89000000009af0a5438000 <<< 2496) |||
    (0x133c1e4300000000064b7696600000000342fbc8c0000 <<< 2688) |||
    (0x3b18adfc5000000023e3ac4800000000239c56c8c0000 <<< 2880) |||
    (0x191f024d1c0000003251348df400000028e5a1bf80000 <<< 3072) |||
    (0x83bf5270000000004a493a6530000000164e9a1648000 <<< 3264) |||
    (0xb00300610000000084694903800000008389b49280000 <<< 3456) |||
    (0x33f00000000000007c0db69e00000 <<< 3648),
    (3, 13), .north⟩

theorem chunk8000 :
    Flat.replay narrow 8000 = some after8000 := by decide +kernel

def after10628 : Walk :=
  ⟨64,
    (0x30c000021000000000000001e00000000000000000000 <<< 1344) |||
    (0xbf53dbe216600000e0c40cc108c000004878180708000 <<< 1536) |||
    (0xf83d3684861000004c93dbaff910000004f15bc396d00 <<< 1728) |||
    (0x31725178c41000006186197dc3100000f006310be1900 <<< 1920) |||
    (0x1120720eee000000131a1b0944c000002a408159f3200 <<< 2112) |||
    (0x7ca7f5ee2800000058708511c000000076cf385990000 <<< 2304) |||
    (0x28f630d470000000305bddf5d000000074170a4b78000 <<< 2496) |||
    (0x128b8fcc9c0400000cfdcbcf84f4000001dede497398000 <<< 2688) |||
    (0x2649bbefe05000002238632808300000205306d08a08000 <<< 2880) |||
    (0x243d817a491c000020be4ec23df400002036f7117f80000 <<< 3072) |||
    (0xe3a98e5d0000000c4a4f409d300000134f8641ce48000 <<< 3264) |||
    (0xb195b68be0000000845e0b19400000008342d1be80000 <<< 3456) |||
    (0x4080a86380000003708c2b1f80000007d3382c710000 <<< 3648) |||
    (0xc000000000000781686600000000084120f90000 <<< 3840) |||
    (0x60000000 <<< 4032),
    (-11, 27), .north⟩

theorem chunk10628 :
    Flat.replay after8000 2628 = some after10628 := by decide +kernel

theorem continued : narrow.run 10628 = some after10628 :=
  (joinAt 10628
      (Flat.replay_agrees chunk8000)
      (Flat.replay_agrees chunk10628) rfl)

theorem tail : BlockCert after10628.state 0 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 382) (-9, 5) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C382
namespace C173

def contact : Walk :=
  ⟨416,
    (0x600000000000000000000000000000000000 <<< 84096) |||
    (0x30000000000000000000000000000000000000000000 <<< 84480) |||
    (0x6800 <<< 85056) |||
    (0x3880000000000 <<< 85440) |||
    (0x110000000000000000000 <<< 85824) |||
    (0x14000000000000000000000000000 <<< 86208) |||
    (0x5e80000000000000000000000000000000000 <<< 86592) |||
    (0x8b8000000000000000000000000000000000000000000 <<< 86976) |||
    (0x81000 <<< 87552) |||
    (0x4200000000000 <<< 87936) |||
    (0x3c0000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (1, -4), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x20000 <<< 85056),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨42,
    (0x13400000000060000000003000000000000000000 <<< 576) |||
    (0x117000000002f400000000280000000008800000000710 <<< 768) |||
    (0x1e000000000840000000040800000 <<< 960) |||
    (0x400000000000000000000000000000000 <<< 1152) |||
    (0x400000 <<< 1344),
    (1, -4), .east⟩

theorem arrived : Flat.replay checkpoint 173 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(1, -4)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-4, -5),
    (-4, -2), (-4, 1), (-4, 2), (-3, -6), (-3, -5),
    (-3, -4), (-3, 0), (-3, 1), (-3, 3), (-2, -6),
    (-2, -4), (-2, -1), (-2, 0), (-2, 4), (-1, -3),
    (-1, 0), (-1, 1), (-1, 4), (0, -3), (0, -2),
    (0, -1), (0, 0), (0, 4), (1, -4), (1, -3),
    (1, 4), (1, 9), (1, 11), (2, 0), (2, 3),
    (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 42) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after2728 : Walk :=
  ⟨42,
    (0xa5cc00000019e6000000000000000000000000000000000 <<< 384) |||
    (0x109900000004015000000183d20000007726800000 <<< 576) |||
    (0x91b700000039ea40000004fc80000000b4480000002034 <<< 768) |||
    (0x46d000011a4118000027674c0000042e2000000086c80000 <<< 960) |||
    (0x1dcac700000d0a64800005c452a0000125332400004ad <<< 1152) |||
    (0x458190000063f8a2000023380280000eae68400002bef600 <<< 1344) |||
    (0x32700000001608000000044a0b4000008a240800001 <<< 1536) |||
    (0x66000 <<< 1728),
    (-13, 10), .west⟩

theorem chunk2728 :
    Flat.replay narrow 2728 = some after2728 := by decide +kernel

theorem continued : narrow.run 2728 = some after2728 :=
  (Flat.replay_agrees chunk2728)

theorem tail : BlockCert after2728.state 0 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 173) (1, -4) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C173
namespace C64

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x4400000000000000000000000000000000000 <<< 86592) |||
    (0x2c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (2, 2), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x40000 <<< 87552),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨26,
    (0x580000220000024000009000004800000c0000000000000 <<< 192) |||
    (0x200000 <<< 384) |||
    (0x4000000000000400 <<< 576),
    (2, 2), .north⟩

theorem arrived : Flat.replay checkpoint 64 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(2, 2)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -3), (-2, 0), (-2, 1),
    (-1, -4), (-1, 1), (0, -4), (0, -2), (0, -1),
    (1, -3), (1, 1), (1, 9), (1, 11), (2, 0),
    (2, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 26) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after888 : Walk :=
  ⟨26,
    (0xc00000000000000000000000000000000000000000000000 <<< 0) |||
    (0x3684008bbd0016bd8003fd2002900400ef31001384800303 <<< 192) |||
    (0x508e0018ce80075f800121d00017d800281200148d2004 <<< 384) |||
    (0x400001998000f790 <<< 576),
    (0, 8), .north⟩

theorem chunk888 :
    Flat.replay narrow 888 = some after888 := by decide +kernel

theorem continued : narrow.run 888 = some after888 :=
  (Flat.replay_agrees chunk888)

theorem tail : BlockCert after888.state 0 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 64) (2, 2) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C64
namespace C79

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x4400000000000000000000000000000000000 <<< 86592) |||
    (0x8c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0xa0000 <<< 87552) |||
    (0x4000000000000 <<< 87936) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (0, 3), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x1000000000000 <<< 87936),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨26,
    (0x1180000220000024000009000004800000c0000000000000 <<< 192) |||
    (0xa00000500000 <<< 384) |||
    (0x4000000000000400 <<< 576),
    (0, 3), .west⟩

theorem arrived : Flat.replay checkpoint 79 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(0, 3)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -3), (-2, 0), (-2, 1),
    (-1, -4), (-1, 1), (0, -4), (0, -2), (0, -1),
    (0, 3), (1, -3), (1, 2), (1, 9), (1, 11),
    (2, 0), (2, 3), (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 26) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after449 : Walk :=
  ⟨26,
    (0x12d000008e00007680006780002f70000834000126000033 <<< 192) |||
    (0x4638001e3a0003500000c8800050000014200004d0000 <<< 384) |||
    (0x4000001e600001e4 <<< 576),
    (-2, 8), .north⟩

theorem chunk449 :
    Flat.replay narrow 449 = some after449 := by decide +kernel

theorem continued : narrow.run 449 = some after449 :=
  (Flat.replay_agrees chunk449)

theorem tail : BlockCert after449.state 0 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 79) (0, 3) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C79
namespace C337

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
    (0x800000000000000000000000000000000000 <<< 89088) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-3, 6), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x200000000000000000000000000000000000 <<< 89088),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨26,
    (0x100000001400007800006480002c10000834000126000033 <<< 192) |||
    (0x5000008b000039a0000a3c0004fd000 <<< 384) |||
    (0x4000000000000400 <<< 576),
    (-3, 6), .west⟩

theorem arrived : Flat.replay checkpoint 337 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-3, 6)] = some toggle := by decide +kernel

def black : List Cell := [
    (-7, 2), (-7, 3), (-6, 3), (-6, 4), (-5, -4),
    (-5, -3), (-5, 0), (-5, 2), (-5, 3), (-5, 5),
    (-4, -5), (-4, -2), (-4, 2), (-4, 3), (-4, 4),
    (-4, 5), (-3, -6), (-3, -5), (-3, -4), (-3, 0),
    (-3, 2), (-3, 4), (-3, 6), (-2, -6), (-2, -4),
    (-2, -1), (-2, 2), (-2, 5), (-1, -2), (-1, -1),
    (-1, 2), (-1, 6), (0, -5), (0, -1), (0, 2),
    (0, 3), (0, 4), (1, -6), (1, -3), (1, -1),
    (1, 4), (1, 9), (1, 11), (2, -6), (2, -3),
    (2, -2), (2, 3), (2, 4), (2, 5), (3, -5),
    (3, -2), (3, 1), (3, 2), (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 26) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after327 : Walk :=
  ⟨26,
    (0x160480001640007860006480002c10000834000126000033 <<< 192) |||
    (0x19f2000fb1c00589f0011708005c6c001f310007be200 <<< 384) |||
    (0x4000000000000433 <<< 576),
    (-4, 6), .north⟩

theorem chunk327 :
    Flat.replay narrow 327 = some after327 := by decide +kernel

theorem continued : narrow.run 327 = some after327 :=
  (Flat.replay_agrees chunk327)

theorem tail : BlockCert after327.state 102 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 337) (-3, 6) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C337

end Langton.Cai7.T0
