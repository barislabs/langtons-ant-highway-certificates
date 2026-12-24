import Jobs.M7.T0.Prefix
import FastNarrow

open Langton Langton.Packed Langton.Shared
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace Langton.Cai7.T0

namespace C442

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
    (0x3710000000000 <<< 87936) |||
    (0xd0f800000000000000000 <<< 88320) |||
    (0x5e380000000000000000000000000 <<< 88704) |||
    (0xf90000000000000000000000000000000000 <<< 89088) |||
    (0x66000000000000000000000000000000000000000000 <<< 89472) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (3, 3), .south⟩

def toggle : Walk :=
  ⟨416,
    (0x8000000000000 <<< 87936),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨54,
    (0xb04000000000020d0000000000049800000000000cc0 <<< 1152) |||
    (0x5000000000001e000000000001920000000 <<< 1344) |||
    (0x1a1f00000000005b880000000001e14000000000058 <<< 1536) |||
    (0x33000000000001f200000000002f1c0000 <<< 1728) |||
    (0x10000000000000000000000000010000000000000 <<< 1920),
    (3, 3), .south⟩

theorem arrived : Flat.replay checkpoint 442 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(3, 3)] = some toggle := by decide +kernel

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
    (1, -1), (1, 1), (1, 2), (1, 3), (1, 9),
    (1, 11), (2, -6), (2, -3), (2, -2), (2, 2),
    (2, 4), (2, 5), (3, -5), (3, -2), (3, 1),
    (3, 2), (3, 3), (3, 4), (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 54) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after6143 : Walk :=
  ⟨54,
    (0x1e6000000000000300000000000000000000000000000000 <<< 384) |||
    (0xa1a80000000000429000000000002f40000000000 <<< 576) |||
    (0x2842752000000a8df0e68000003d93800c000000479a006 <<< 768) |||
    (0x10000001fac4c840000000670d4400000000e346e1000000 <<< 960) |||
    (0x4274e30f68000119854498c00004b3bd24c600000a672cd <<< 1152) |||
    (0x6380240006e92e7f32d0003cc79bd15180017f994dcd2c00 <<< 1344) |||
    (0x5e1ab62a7000021421be6480000074180e8a000016d6 <<< 1536) |||
    (0xee08da10000285d2063840000b9f9d6cc900000fdb059c5c <<< 1728) |||
    (0x100000c14f0f5c4000067cbea8e100002c6df10684000086 <<< 1920) |||
    (0x308ab30000000183d4b20000000b783d840000002282f2 <<< 2112) |||
    (0x10000000000040e0000000000112800000000002d0000000 <<< 2304) |||
    (0x1f8000000000008 <<< 2496),
    (-23, 4), .west⟩

theorem chunk6143 :
    Flat.replay narrow 6143 = some after6143 := by decide +kernel

theorem continued : narrow.run 6143 = some after6143 :=
  (Flat.replay_agrees chunk6143)

theorem tail : BlockCert after6143.state 0 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 442) (3, 3) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C442
namespace C259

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
    (0x8b000 <<< 87552) |||
    (0x4000000000000 <<< 87936) |||
    (0x3c0000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-4, 3), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x100000000000 <<< 87936),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨52,
    (0x24c00000000001980000000000000000000000000 <<< 960) |||
    (0xf000000000003240000000000582000000000041a000 <<< 1152) |||
    (0x4000000000022c000000000021e000000000000a0000000 <<< 1344) |||
    (0xf000000000001 <<< 1536) |||
    (0x800000000000000000000000000000 <<< 1728) |||
    (0x80000000 <<< 1920),
    (-4, 3), .west⟩

theorem arrived : Flat.replay checkpoint 259 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-4, 3)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-4, -5),
    (-4, -2), (-4, 1), (-4, 2), (-4, 3), (-3, -6),
    (-3, -5), (-3, -4), (-3, 0), (-3, 1), (-3, 2),
    (-2, -6), (-2, -4), (-2, -1), (-2, 1), (-2, 4),
    (-1, -2), (-1, -1), (-1, 2), (-1, 4), (0, -5),
    (0, -1), (0, 4), (1, -6), (1, -3), (1, -1),
    (1, 4), (1, 9), (1, 11), (2, -6), (2, -3),
    (2, -2), (2, 3), (3, -5), (3, -2), (3, 1),
    (3, 2), (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 52) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after5272 : Walk :=
  ⟨52,
    (0xf00000000000000000000000000000000000000000 <<< 0) |||
    (0x5f6740000000071458000000002487000000000190800000 <<< 192) |||
    (0x4000000007b660000000001f6680000000000fe400000000 <<< 384) |||
    (0x637f2000000017855200000001ffeaa00000000a241 <<< 576) |||
    (0x5a2323000000f88f7df00000007c0fb600000000efebe000 <<< 768) |||
    (0x17000015d35e80300001c8451e0400000bc9f09340000065 <<< 960) |||
    (0x7c75f4080000070831908c000020aa5933200001c0c934 <<< 1152) |||
    (0xbae6000000027f3fa000000022ff7660000003390b89c000 <<< 1344) |||
    (0x80000003818b18000000517fee00000004b477200000003e <<< 1536) |||
    (0x18e75000000001459a800000001c79480000001e4a39 <<< 1728) |||
    (0x7b8800000000078500000000005c0f0000000002b4a60000 <<< 1920) |||
    (0x5bc8000000000451c0000000005a7c000000000 <<< 2112) |||
    (0x18000000000003f30 <<< 2304),
    (-2, 15), .west⟩

theorem chunk5272 :
    Flat.replay narrow 5272 = some after5272 := by decide +kernel

theorem continued : narrow.run 5272 = some after5272 :=
  (Flat.replay_agrees chunk5272)

theorem tail : BlockCert after5272.state 103 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 259) (-4, 3) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C259
namespace C2

def contact : Walk :=
  ⟨416,
    (0x3000000000000000000000000000000000000 <<< 86592) |||
    (0x40000000000000000000000000000000000000000000 <<< 86976) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (1, -1), .south⟩

def toggle : Walk :=
  ⟨416,
    (0x20000000000000000000000000000 <<< 86208),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨28,
    (0x80000000000000000000000000000000000000000000000 <<< 192) |||
    (0x1000000c00000 <<< 384) |||
    (0x80000000000000800000000000000000000 <<< 576),
    (1, -1), .south⟩

theorem arrived : Flat.replay checkpoint 2 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(1, -1)] = some toggle := by decide +kernel

def black : List Cell := [
    (-2, 1), (0, 0), (1, -1), (1, 0), (1, 9),
    (1, 11)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 28) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after1406 : Walk :=
  ⟨28,
    (0x2efa000390c00072180000c000000000000000000000000 <<< 0) |||
    (0x4f25001c1e800104740010e3c0010eb40010444000991200 <<< 192) |||
    (0x5f800097d00003ee00017e40001d27c000903200034c7001 <<< 384) |||
    (0x699800093e4001218e0011b3e00117040010 <<< 576),
    (-4, 6), .south⟩

theorem chunk1406 :
    Flat.replay narrow 1406 = some after1406 := by decide +kernel

theorem continued : narrow.run 1406 = some after1406 :=
  (Flat.replay_agrees chunk1406)

theorem tail : BlockCert after1406.state 98 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 2) (1, -1) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C2
namespace C174

def contact : Walk :=
  ⟨416,
    (0x600000000000000000000000000000000000 <<< 84096) |||
    (0x30000000000000000000000000000000000000000000 <<< 84480) |||
    (0x26800 <<< 85056) |||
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
    (1, -5), .south⟩

def toggle : Walk :=
  ⟨416,
    (0x200000000000000000000000000000000000000000000 <<< 84480),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x2300000600000000000000000000000000000000000000 <<< 0) |||
    (0x4200008100008b80005e80001400001100003880002680 <<< 192) |||
    (0x2000000000002000000000000000000000000000003c00 <<< 384),
    (1, -5), .south⟩

theorem arrived : Flat.replay checkpoint 174 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(1, -5)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-4, -5),
    (-4, -2), (-4, 1), (-4, 2), (-3, -6), (-3, -5),
    (-3, -4), (-3, 0), (-3, 1), (-3, 3), (-2, -6),
    (-2, -4), (-2, -1), (-2, 0), (-2, 4), (-1, -3),
    (-1, 0), (-1, 1), (-1, 4), (0, -3), (0, -2),
    (0, -1), (0, 0), (0, 4), (1, -5), (1, -4),
    (1, -3), (1, 4), (1, 9), (1, 11), (2, 0),
    (2, 3), (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after539 : Walk :=
  ⟨24,
    (0x9089005c350033f480001680000f0000060000000000000 <<< 0) |||
    (0x514000aa0000d180031a4007a3e00b0b900836f8085138 <<< 192) |||
    (0x20000000000020000000000000000003000004800039c0 <<< 384),
    (-5, -4), .west⟩

theorem chunk539 :
    Flat.replay narrow 539 = some after539 := by decide +kernel

theorem continued : narrow.run 539 = some after539 :=
  (Flat.replay_agrees chunk539)

theorem tail : BlockCert after539.state 100 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 174) (1, -5) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C174
namespace C155

def contact : Walk :=
  ⟨416,
    (0x20000000000000000000000000000000000000000000 <<< 84480) |||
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
    (-4, -5), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x10000000000000000000000000000000000000000000 <<< 84480),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x300000000000000000000000000000000000000000000 <<< 0) |||
    (0x4200008100008b80005e80001400001100002380001a80 <<< 192) |||
    (0x2000000000002000000000000000000000000000003c00 <<< 384),
    (-4, -5), .west⟩

theorem arrived : Flat.replay checkpoint 155 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-4, -5)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-4, -5),
    (-4, -3), (-4, -2), (-4, 1), (-4, 2), (-3, -5),
    (-3, -4), (-3, -3), (-3, 0), (-3, 1), (-3, 3),
    (-2, -1), (-2, 0), (-2, 4), (-1, -4), (-1, 0),
    (-1, 1), (-1, 4), (0, -4), (0, -2), (0, -1),
    (0, 0), (0, 4), (1, -3), (1, 4), (1, 9),
    (1, 11), (2, 0), (2, 3), (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after382 : Walk :=
  ⟨24,
    (0x10480010c80009900006600000000000000000000000000 <<< 0) |||
    (0xf71000f0a000b000000280003c0000c900016380010680 <<< 192) |||
    (0x2000000000002000003000007e6000b790008a3800b4f8 <<< 384),
    (-3, 4), .west⟩

theorem chunk382 :
    Flat.replay narrow 382 = some after382 := by decide +kernel

theorem continued : narrow.run 382 = some after382 :=
  (Flat.replay_agrees chunk382)

theorem tail : BlockCert after382.state 103 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 155) (-4, -5) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C155
namespace C5

def contact : Walk :=
  ⟨416,
    (0x30000000000000000000000000000 <<< 86208) |||
    (0x2000000000000000000000000000000000000 <<< 86592) |||
    (0x40000000000000000000000000000000000000000000 <<< 86976) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-1, 0), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x800000000000000000000000000000000000 <<< 86592),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x400002800003000000000000000000000 <<< 192) |||
    (0x2000000000002000000000000000000000000000000000 <<< 384),
    (-1, 0), .west⟩

theorem arrived : Flat.replay checkpoint 5 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-1, 0)] = some toggle := by decide +kernel

def black : List Cell := [
    (-2, 1), (-1, 0), (0, -1), (1, -1), (1, 0),
    (1, 9), (1, 11)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after192 : Walk :=
  ⟨24,
    (0x16800012c0000ae0000860001d60001fa0000b400007800 <<< 192) |||
    (0x200000000000200000000000000000000000600000f000 <<< 384),
    (1, -2), .east⟩

theorem chunk192 :
    Flat.replay narrow 192 = some after192 := by decide +kernel

theorem continued : narrow.run 192 = some after192 :=
  (Flat.replay_agrees chunk192)

theorem tail : BlockCert after192.state 102 (2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 5) (-1, 0) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C5

end Langton.Cai7.T0
