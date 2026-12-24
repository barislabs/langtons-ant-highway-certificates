import Jobs.M7.T0.Prefix
import FastNarrow

open Langton Langton.Packed Langton.Shared
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace Langton.Cai7.T0

namespace C200

def contact : Walk :=
  ⟨416,
    (0x6600000000000000000000000000000000000 <<< 84096) |||
    (0x930000000000000000000000000000000000000000000 <<< 84480) |||
    (0x46800 <<< 85056) |||
    (0x18880000000000 <<< 85440) |||
    (0x110000000000000000000 <<< 85824) |||
    (0x14000000000000000000000000000 <<< 86208) |||
    (0x5e80000000000000000000000000000000000 <<< 86592) |||
    (0x8b8000000000000000000000000000000000000000000 <<< 86976) |||
    (0x81000 <<< 87552) |||
    (0x4200000000000 <<< 87936) |||
    (0x3c0000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (4, -4), .south⟩

def toggle : Walk :=
  ⟨416,
    (0x100000 <<< 85056),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨48,
    (0x9300000000006600000000000000000000000000000 <<< 768) |||
    (0x1400000000001100000000018880000000014680000 <<< 960) |||
    (0x4200000000008100000000008b80000000005e80000 <<< 1152) |||
    (0x3c00000 <<< 1344) |||
    (0x2000000000000000000000002000000000000000000 <<< 1536),
    (4, -4), .south⟩

theorem arrived : Flat.replay checkpoint 200 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(4, -4)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-4, -5),
    (-4, -2), (-4, 1), (-4, 2), (-3, -6), (-3, -5),
    (-3, -4), (-3, 0), (-3, 1), (-3, 3), (-2, -6),
    (-2, -4), (-2, -1), (-2, 0), (-2, 4), (-1, -3),
    (-1, 0), (-1, 1), (-1, 4), (0, -5), (0, -2),
    (0, -1), (0, 0), (0, 4), (1, -6), (1, 4),
    (1, 9), (1, 11), (2, -6), (2, -4), (2, 0),
    (2, 3), (3, -5), (3, -3), (3, 1), (3, 2),
    (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 48) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after6367 : Walk :=
  ⟨48,
    (0x8004000000004200000000003c0000000000000000 <<< 192) |||
    (0xffa38200000000670200000000290400000000e1fc00 <<< 384) |||
    (0x3020288000002e056aa000003803c1c00000100b2c400 <<< 576) |||
    (0x41da32180000fad48d480000f45d49f800005116d0680 <<< 768) |||
    (0x3774ed5080000e0c08ec80000e858b92800004db8ae780 <<< 960) |||
    (0x80de4cf1d00083e171796000820fc7a8e0004d95db2020 <<< 1152) |||
    (0x14d624d8e000b57bb14f6000fcdfb324a0008a84b79790 <<< 1344) |||
    (0x66a231c80000b200b85c00008855bc0d8000451012ae40 <<< 1536) |||
    (0x598460000000a81d3800000095c1200000034f1723000 <<< 1728) |||
    (0x1aef980000002e68f40000003c59de000000108dba000 <<< 1920) |||
    (0x600000000000c000000000016f980000000104140000 <<< 2112),
    (-6, 19), .west⟩

theorem chunk6367 :
    Flat.replay narrow 6367 = some after6367 := by decide +kernel

theorem continued : narrow.run 6367 = some after6367 :=
  (Flat.replay_agrees chunk6367)

theorem tail : BlockCert after6367.state 25 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 200) (4, -4) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C200
namespace C0

def contact : Walk :=
  ⟨416,
    (0x40000000000000000000000000000000000000000000 <<< 86976) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (0, 0), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x1000000000000000000000000000000000000 <<< 86592),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨34,
    (0x8000000080000 <<< 576) |||
    (0x4000000000000000000000000000000000 <<< 768) |||
    (0x400 <<< 960),
    (0, 0), .north⟩

theorem arrived : Flat.replay checkpoint 0 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(0, 0)] = some toggle := by decide +kernel

def black : List Cell := [
    (-2, 1), (0, 0), (1, 9), (1, 11)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 34) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after3798 : Walk :=
  ⟨34,
    (0x90dc0019e4fe000003c00000000000000000000000000000 <<< 0) |||
    (0x20104dac3802022cf8003e9c2a0007320060071f0328009e <<< 192) |||
    (0x311c0100208282400ca12c50055bb0ee010025e98040d753 <<< 384) |||
    (0x8c1000fbea44008d1241003e67ba400cb4ea900584a24401 <<< 576) |||
    (0x25b60000055856000138c30000e7328c003f6b0c8004a2 <<< 768) |||
    (0x180000000900000004f98000312c90001e288e000b4a1e8 <<< 960),
    (9, 7), .south⟩

theorem chunk3798 :
    Flat.replay narrow 3798 = some after3798 := by decide +kernel

theorem continued : narrow.run 3798 = some after3798 :=
  (Flat.replay_agrees chunk3798)

theorem tail : BlockCert after3798.state 99 (2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 0) (0, 0) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C0
namespace C71

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x4400000000000000000000000000000000000 <<< 86592) |||
    (0xec0000000000000000000000000000000000000000000 <<< 86976) |||
    (0xa0000 <<< 87552) |||
    (0x2000000000000 <<< 87936) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (2, 3), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x4000000000000 <<< 87936),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨30,
    (0x12000000300000000000000000000000000000000000000 <<< 192) |||
    (0x30000001400000076000000880000009000000240000 <<< 384) |||
    (0x10000000000000000000000000000000000000000 <<< 576) |||
    (0x10000000 <<< 768),
    (2, 3), .east⟩

theorem arrived : Flat.replay checkpoint 71 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(2, 3)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -3), (-2, 0), (-2, 1),
    (-1, -4), (-1, 1), (0, -4), (0, -2), (0, -1),
    (1, -3), (1, 1), (1, 2), (1, 3), (1, 9),
    (1, 11), (2, 0), (2, 1), (2, 3), (3, 1),
    (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 30) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after2544 : Walk :=
  ⟨30,
    (0x840501e2081c252020213c81007807f80000000000000000 <<< 0) |||
    (0x5a48e0247811005c6754010f0d480eac12a03646a70024e4 <<< 192) |||
    (0x4001e1e8000675580015b4600052f200334b88018f17180b <<< 384) |||
    (0x420003181c001e384000b4d080025d688006da67000ab71 <<< 576) |||
    (0x10f00000 <<< 768),
    (10, -7), .east⟩

theorem chunk2544 :
    Flat.replay narrow 2544 = some after2544 := by decide +kernel

theorem continued : narrow.run 2544 = some after2544 :=
  (Flat.replay_agrees chunk2544)

theorem tail : BlockCert after2544.state 0 (2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 71) (2, 3) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C71
namespace C40

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0xc00000000000 <<< 85440) |||
    (0xa0000000000000000000 <<< 85824) |||
    (0x22000000000000000000000000000 <<< 86208) |||
    (0x2400000000000000000000000000000000000 <<< 86592) |||
    (0x1c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (0, -2), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x100000000000000000000 <<< 85824),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x1c00002400002200001a00000c00001800 <<< 192) |||
    (0x2000000000002000000000000000000000000000000000 <<< 384),
    (0, -2), .north⟩

theorem arrived : Flat.replay checkpoint 40 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(0, -2)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -3), (-2, 0), (-2, 1),
    (-1, -4), (-1, -3), (-1, -2), (-1, 1), (0, -4),
    (0, -2), (0, 1), (1, -1), (1, 0), (1, 9),
    (1, 11)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after729 : Walk :=
  ⟨24,
    (0x2cd00007e0000cc0000000000000000000000000000000 <<< 0) |||
    (0x4915c0e75680f8cd804fa680385e0012c7000ec10004a10 <<< 192) |||
    (0x20000000000020000300000780000b7330095388051e5c <<< 384),
    (3, 2), .east⟩

theorem chunk729 :
    Flat.replay narrow 729 = some after729 := by decide +kernel

theorem continued : narrow.run 729 = some after729 :=
  (Flat.replay_agrees chunk729)

theorem tail : BlockCert after729.state 100 (2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 40) (0, -2) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C40
namespace C356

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
    (0xf00000000000000000000000000000000000 <<< 89088) |||
    (0x60000000000000000000000000000000000000000000 <<< 89472) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-6, 6), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x40000000000000000000000000000000000 <<< 89088),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x9300006600000000000000000000000000000000000000 <<< 0) |||
    (0x51e0009fa0008000000280003c0000c900016080010680 <<< 192) |||
    (0x2000000000002000000000000600000f400046400071c0 <<< 384),
    (-6, 6), .north⟩

theorem arrived : Flat.replay checkpoint 356 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-6, 6)] = some toggle := by decide +kernel

def black : List Cell := [
    (-7, 2), (-7, 3), (-6, 3), (-6, 4), (-6, 5),
    (-6, 6), (-5, -4), (-5, -3), (-5, 0), (-5, 2),
    (-5, 3), (-5, 4), (-4, -5), (-4, -2), (-4, 2),
    (-4, 3), (-4, 4), (-4, 6), (-3, -6), (-3, -5),
    (-3, -4), (-3, 0), (-3, 2), (-3, 5), (-3, 6),
    (-3, 7), (-2, -6), (-2, -4), (-2, -1), (-2, 2),
    (-2, 5), (-2, 6), (-2, 7), (-1, -2), (-1, -1),
    (-1, 2), (-1, 6), (0, -5), (0, -1), (0, 2),
    (0, 3), (0, 4), (1, -6), (1, -3), (1, -1),
    (1, 4), (1, 9), (1, 11), (2, -6), (2, -3),
    (2, -2), (2, 3), (2, 4), (2, 5), (3, -5),
    (3, -2), (3, 1), (3, 2), (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after373 : Walk :=
  ⟨24,
    (0x8fd00065500003480001680000f0000060000000000000 <<< 0) |||
    (0x51d000825000df3000a050011c480133040124940165b8 <<< 192) |||
    (0x2000000000002000000000000660000f100046380071b8 <<< 384),
    (-7, -4), .west⟩

theorem chunk373 :
    Flat.replay narrow 373 = some after373 := by decide +kernel

theorem continued : narrow.run 373 = some after373 :=
  (Flat.replay_agrees chunk373)

theorem tail : BlockCert after373.state 0 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 356) (-6, 6) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C356

end Langton.Cai7.T0
