import Jobs.M7.T0.Prefix
import FastNarrow

open Langton Langton.Packed Langton.Shared
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace Langton.Cai7.T0

namespace C371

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
    (0x46600000000000000000000000000 <<< 88704) |||
    (0xfc0000000000000000000000000000000000 <<< 89088) |||
    (0x66000000000000000000000000000000000000000000 <<< 89472) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-8, 5), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x100000000000000000000000000 <<< 88704),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨66,
    (0x1260000000000000033000000000000000000000 <<< 1728) |||
    (0x64800000000000002c10000000000000083400000 <<< 1920) |||
    (0x1000000000000000001400000000000000780000000 <<< 2112) |||
    (0x38800000000000000a3c00000000000004fd00000000 <<< 2304) |||
    (0xcc000000000000007e000000000000008ce000000000 <<< 2496) |||
    (0x400000000000000000000000000000 <<< 2688) |||
    (0x400000000000000 <<< 2880),
    (-8, 5), .west⟩

theorem arrived : Flat.replay checkpoint 371 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-8, 5)] = some toggle := by decide +kernel

def black : List Cell := [
    (-8, 5), (-7, 2), (-7, 3), (-7, 5), (-7, 7),
    (-6, 3), (-6, 5), (-6, 6), (-6, 7), (-5, -4),
    (-5, -3), (-5, 0), (-5, 2), (-5, 3), (-5, 6),
    (-4, -5), (-4, -2), (-4, 2), (-4, 3), (-4, 4),
    (-4, 6), (-3, -6), (-3, -5), (-3, -4), (-3, 0),
    (-3, 2), (-3, 5), (-3, 6), (-3, 7), (-2, -6),
    (-2, -4), (-2, -1), (-2, 2), (-2, 5), (-2, 6),
    (-2, 7), (-1, -2), (-1, -1), (-1, 2), (-1, 6),
    (0, -5), (0, -1), (0, 2), (0, 3), (0, 4),
    (1, -6), (1, -3), (1, -1), (1, 4), (1, 9),
    (1, 11), (2, -6), (2, -3), (2, -2), (2, 3),
    (2, 4), (2, 5), (3, -5), (3, -2), (3, 1),
    (3, 2), (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 66) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after8000 : Walk :=
  ⟨66,
    (0x3f0000000000000000000000000000000000000000000000 <<< 576) |||
    (0x140206000000000e04ff0300000000010200000000000000 <<< 768) |||
    (0x3dce8000000001aa4452f000000000168804b40000000029 <<< 960) |||
    (0xc51000000001bdb2ba4e0000000070059716800000000997 <<< 1152) |||
    (0xd00000000032499da40000000017dbf79700000000045b98 <<< 1344) |||
    (0xe38c2f4b8000000012fb0c6a800000000364ee4e <<< 1536) |||
    (0x1b0befd50000000000a92177c0000000029083f524 <<< 1728) |||
    (0x7c56199a000000001c781f498000000007dcb19d200 <<< 1920) |||
    (0x21d2d988000000001e9e38500000000009c19ef50000 <<< 2112) |||
    (0x1355cb3900000000052be5fa4000000001129706500000 <<< 2304) |||
    (0xa6a1b01e00000000232622f300000000047781c3c000000 <<< 2496) |||
    (0xa0e22100000000000bddf2640000000016df398f80000000 <<< 2688) |||
    (0xc240000000016800583800000000487f119a000000000 <<< 2880) |||
    (0x600018600000000030 <<< 3072),
    (4, -5), .west⟩

theorem chunk8000 :
    Flat.replay narrow 8000 = some after8000 := by decide +kernel

def after13936 : Walk :=
  ⟨66,
    (0x41880000000000000924000000000000019e000000 <<< 0) |||
    (0x291036e40000000001f80309000000000000017820000000 <<< 192) |||
    (0x72618967f680000f062e0b2003c00001122652c800600000 <<< 384) |||
    (0x7aff110240000081f0bcc8c050000009d7e0e86052000027 <<< 576) |||
    (0x8c2245900000279f40a1983e00000c00198851f380000098 <<< 768) |||
    (0xe3122000000c2d9567878c000005e0a24ae0fb80000101e7 <<< 960) |||
    (0x8d600000004251e1f9ce0000001386eb2b5c0000001d8a91 <<< 1152) |||
    (0xed00000000932ef5a300000005ff71f71b40000001c86905 <<< 1344) |||
    (0x40000004531155500800000102c55324ca000000246e8def <<< 1536) |||
    (0x1c0b89853bb00000025c0a067f0a00000068dbbdcd7c <<< 1728) |||
    (0x141de4952a20000000cad74b179c000005f74cce6ba50 <<< 1920) |||
    (0x2835dee2340000000ed27e3cd000000001263d9d0f3000 <<< 2112) |||
    (0x71d5ca8e20000000f49be5cf6800000077b69716640000 <<< 2304) |||
    (0xa6a1b018000000002326220300000000047781bc1000000 <<< 2496) |||
    (0xa0e22100000000000bddf2640000000016df398f80000000 <<< 2688) |||
    (0xc240000000016800583800000000487f119a000000000 <<< 2880) |||
    (0x600018600000000030 <<< 3072),
    (-22, -21), .west⟩

theorem chunk13936 :
    Flat.replay after8000 5936 = some after13936 := by decide +kernel

theorem continued : narrow.run 13936 = some after13936 :=
  (joinAt 13936
      (Flat.replay_agrees chunk8000)
      (Flat.replay_agrees chunk13936) rfl)

theorem tail : BlockCert after13936.state 100 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 371) (-8, 5) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C371
namespace C270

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
    (0x3e8000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-5, 5), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x800000000000000000000000000 <<< 88704),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨44,
    (0xc00000000198000000000000000000000000000000000000 <<< 576) |||
    (0xf000000000324000000005820000000041a0000000024 <<< 768) |||
    (0x104000000002200000000021e0000000000a000000 <<< 960) |||
    (0x2000000000fa00 <<< 1152) |||
    (0x800000000000000000000080000000000 <<< 1344),
    (-5, 5), .north⟩

theorem arrived : Flat.replay checkpoint 270 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-5, 5)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-5, 4),
    (-5, 5), (-4, -5), (-4, -2), (-4, 1), (-4, 3),
    (-3, -6), (-3, -5), (-3, -4), (-3, 0), (-3, 1),
    (-3, 4), (-2, -6), (-2, -4), (-2, -1), (-2, 1),
    (-2, 4), (-1, -2), (-1, -1), (-1, 2), (-1, 4),
    (0, -5), (0, -1), (0, 4), (1, -6), (1, -3),
    (1, -1), (1, 4), (1, 9), (1, 11), (2, -6),
    (2, -3), (2, -2), (2, 3), (3, -5), (3, -2),
    (3, 1), (3, 2), (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 44) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after2365 : Walk :=
  ⟨44,
    (0x2ea0000000021c00000000138000000000c000000 <<< 384) |||
    (0x8dfe80001fcc80240000bfb7db40000653141800000f19e3 <<< 576) |||
    (0x7f4a607d000750087e00002215b15c0001bdf1b0800015b <<< 768) |||
    (0x84d38000000d2d680c0001d08199200025c5d20700 <<< 960) |||
    (0x3a14000001850ee000002c447a0000023e7c000000128748 <<< 1152) |||
    (0x840000000840e0000000070e00000009e84000000c <<< 1344) |||
    (0x78000 <<< 1536),
    (-18, -3), .west⟩

theorem chunk2365 :
    Flat.replay narrow 2365 = some after2365 := by decide +kernel

theorem continued : narrow.run 2365 = some after2365 :=
  (Flat.replay_agrees chunk2365)

theorem tail : BlockCert after2365.state 0 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 270) (-5, 5) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C270
namespace C130

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x5d80000000000000000000000000000000000 <<< 86592) |||
    (0x8a0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x81000 <<< 87552) |||
    (0x4200000000000 <<< 87936) |||
    (0x3c0000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-5, 1), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x8000000000000000000000000000000000000000000 <<< 86976),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨32,
    (0x8a8000005d80000012000000120000002400000018000 <<< 384) |||
    (0x3c0000004200000081000 <<< 576) |||
    (0x20000000000000002000000000000 <<< 768),
    (-5, 1), .north⟩

theorem arrived : Flat.replay checkpoint 130 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-5, 1)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, 0), (-5, 1), (-4, 0), (-4, 2), (-3, -2),
    (-3, -1), (-3, 1), (-3, 3), (-2, -3), (-2, 0),
    (-2, 4), (-1, -4), (-1, 0), (-1, 1), (-1, 4),
    (0, -4), (0, -2), (0, -1), (0, 0), (0, 4),
    (1, -3), (1, 4), (1, 9), (1, 11), (2, 0),
    (2, 3), (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 32) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after832 : Walk :=
  ⟨32,
    (0x2f12a8001981a4000300b4000000780000003000000000 <<< 192) |||
    (0xa89200001d5f000121148002218fc007f739c0078f1c8 <<< 384) |||
    (0xc3cc000184920002c0c70002387d00013f200 <<< 576) |||
    (0x20000000000000002000000000000 <<< 768),
    (-9, -3), .north⟩

theorem chunk832 :
    Flat.replay narrow 832 = some after832 := by decide +kernel

theorem continued : narrow.run 832 = some after832 :=
  (Flat.replay_agrees chunk832)

theorem tail : BlockCert after832.state 99 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 130) (-5, 1) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C130
namespace C149

def contact : Walk :=
  ⟨416,
    (0x19000 <<< 85056) |||
    (0x2200000000000 <<< 85440) |||
    (0x110000000000000000000 <<< 85824) |||
    (0x14000000000000000000000000000 <<< 86208) |||
    (0x5e80000000000000000000000000000000000 <<< 86592) |||
    (0x8b8000000000000000000000000000000000000000000 <<< 86976) |||
    (0x81000 <<< 87552) |||
    (0x4200000000000 <<< 87936) |||
    (0x3c0000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-5, -4), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x800 <<< 85056),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x4200008100008b80005e80001400001100002200001980 <<< 192) |||
    (0x2000000000002000000000000000000000000000003c00 <<< 384),
    (-5, -4), .west⟩

theorem arrived : Flat.replay checkpoint 149 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-5, -4)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, 0), (-5, 1), (-4, -4), (-4, -2),
    (-4, 1), (-4, 2), (-3, -3), (-3, 0), (-3, 1),
    (-3, 3), (-2, -1), (-2, 0), (-2, 4), (-1, -4),
    (-1, 0), (-1, 1), (-1, 4), (0, -4), (0, -2),
    (0, -1), (0, 0), (0, 4), (1, -3), (1, 4),
    (1, 9), (1, 11), (2, 0), (2, 3), (3, 1),
    (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after344 : Walk :=
  ⟨24,
    (0x9240006480000300000000000000000000000000000000 <<< 0) |||
    (0xf71000f0a000b000000280003c0000c900016200010440 <<< 192) |||
    (0x2000000000002000003000007e6000b790008a3800b4f8 <<< 384),
    (-3, 4), .west⟩

theorem chunk344 :
    Flat.replay narrow 344 = some after344 := by decide +kernel

theorem continued : narrow.run 344 = some after344 :=
  (Flat.replay_agrees chunk344)

theorem tail : BlockCert after344.state 103 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 149) (-5, -4) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C149

end Langton.Cai7.T0
