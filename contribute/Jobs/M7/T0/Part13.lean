import Jobs.M7.T0.Prefix
import FastNarrow

open Langton Langton.Packed Langton.Shared
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace Langton.Cai7.T0

namespace C328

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
    (0x7f4000000000000000000 <<< 88320) |||
    (0x45800000000000000000000000000 <<< 88704) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-2, 6), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x400000000000000000000000000000000000 <<< 89088),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨54,
    (0xb04000000000020d0000000000049800000000000cc0 <<< 1152) |||
    (0x5000000000001e000000000001920000000 <<< 1344) |||
    (0xfe8000000000028f000000000013f4000000000040 <<< 1536) |||
    (0x80000000000022c00000 <<< 1728) |||
    (0x10000000000000000000000000010000000000000 <<< 1920),
    (-2, 6), .north⟩

theorem arrived : Flat.replay checkpoint 328 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-2, 6)] = some toggle := by decide +kernel

def black : List Cell := [
    (-7, 2), (-7, 3), (-6, 3), (-6, 4), (-5, -4),
    (-5, -3), (-5, 0), (-5, 2), (-5, 3), (-5, 5),
    (-4, -5), (-4, -2), (-4, 2), (-4, 3), (-4, 4),
    (-4, 5), (-3, -6), (-3, -5), (-3, -4), (-3, 0),
    (-3, 2), (-3, 4), (-2, -6), (-2, -4), (-2, -1),
    (-2, 2), (-2, 4), (-2, 5), (-2, 6), (-1, -2),
    (-1, -1), (-1, 2), (-1, 4), (0, -5), (0, -1),
    (0, 2), (0, 3), (0, 4), (1, -6), (1, -3),
    (1, -1), (1, 4), (1, 9), (1, 11), (2, -6),
    (2, -3), (2, -2), (2, 3), (2, 4), (2, 5),
    (3, -5), (3, -2), (3, 1), (3, 2), (4, -4),
    (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 54) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after8000 : Walk :=
  ⟨54,
    (0x49ffc200000000c003f0000000000000000000000000000 <<< 384) |||
    (0x20000000170a2080000000c3f98100000003880704000000 <<< 576) |||
    (0xd6440b00000000905e10000000034f184000000035f10 <<< 768) |||
    (0x7f0400000170783210000003209503400000032cb43e0000 <<< 960) |||
    (0x45e22026800000de410978000002a50b2c7000000fc87 <<< 1152) |||
    (0xef1a00000042e6d5e800000ab1931fb000003a69ebe9e00 <<< 1344) |||
    (0xbcb463400000bbfce23c000003a828acc800000418 <<< 1536) |||
    (0x811804b00000b628bb01000003fc202cc40000058ec41d10 <<< 1728) |||
    (0x80000367fcfd29000015508787a400007b09fe382000009 <<< 1920) |||
    (0x4d8617c700000168722a54000003001863000000515f948 <<< 2112) |||
    (0x5c00000010001ca00000007b4435cc0000013298a1880000 <<< 2304) |||
    (0x57a0e00000000262fe8000000061ad0000000002b918 <<< 2496) |||
    (0x1e0180000000009f0900000 <<< 2688),
    (2, -14), .north⟩

theorem chunk8000 :
    Flat.replay narrow 8000 = some after8000 := by decide +kernel

def after8515 : Walk :=
  ⟨54,
    (0x3e400020000000e2c05f000000013c02000000000333f000 <<< 384) |||
    (0x4000000029f23000000000c3fa03000000047002f4000000 <<< 576) |||
    (0x1643f30000000b1352700000005550c9c0000001265c8 <<< 768) |||
    (0x4c04000001707ac910000003209fd7400000032cac5e0000 <<< 960) |||
    (0x45e22026800000de410978000002a50b2c7000000fc87 <<< 1152) |||
    (0xef1a00000042e6d5e800000ab1931fb000003a69ebe9e00 <<< 1344) |||
    (0xbcb463400000bbfce23c000003a828acc800000418 <<< 1536) |||
    (0x811804b00000b628bb01000003fc202cc40000058ec41d10 <<< 1728) |||
    (0x80000367fcfd29000015508787a400007b09fe382000009 <<< 1920) |||
    (0x4d8617c700000168722a54000003001863000000515f948 <<< 2112) |||
    (0x5c00000010001ca00000007b4435cc0000013298a1880000 <<< 2304) |||
    (0x57a0e00000000262fe8000000061ad0000000002b918 <<< 2496) |||
    (0x1e0180000000009f0900000 <<< 2688),
    (0, -17), .east⟩

theorem chunk8515 :
    Flat.replay after8000 515 = some after8515 := by decide +kernel

theorem continued : narrow.run 8515 = some after8515 :=
  (joinAt 8515
      (Flat.replay_agrees chunk8000)
      (Flat.replay_agrees chunk8515) rfl)

theorem tail : BlockCert after8515.state 103 (2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 328) (-2, 6) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C328
namespace C10

def contact : Walk :=
  ⟨416,
    (0x30000000000000000000000000000 <<< 86208) |||
    (0x3000000000000000000000000000000000000 <<< 86592) |||
    (0x1c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-1, -1), .south⟩

def toggle : Walk :=
  ⟨416,
    (0x8000000000000000000000000000 <<< 86208),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨44,
    (0xe00000000000000000000000000000000000000000000 <<< 768) |||
    (0x70000000000c0000000 <<< 960) |||
    (0x800000000000000000000080000000000 <<< 1344),
    (-1, -1), .south⟩

theorem arrived : Flat.replay checkpoint 10 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-1, -1)] = some toggle := by decide +kernel

def black : List Cell := [
    (-2, 1), (-1, -1), (-1, 1), (0, -1), (0, 0),
    (0, 1), (1, -1), (1, 0), (1, 9), (1, 11)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 44) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after2778 : Walk :=
  ⟨44,
    (0xc0000600f0000000002d000000000060000000000c000000 <<< 384) |||
    (0xbe49200000a00a7100017cbf18d0001c276926000090aa0c <<< 576) |||
    (0x91735310000ba415970001cb0ed050001f3e9d58000099 <<< 768) |||
    (0x41000012405c10000b668d6100014eac2a100010f9344100 <<< 960) |||
    (0x77e8cc000065fb3320000b0093010000959148100005c270 <<< 1152) |||
    (0x98600000000309c0000000d8380000003 <<< 1344),
    (-10, -8), .south⟩

theorem chunk2778 :
    Flat.replay narrow 2778 = some after2778 := by decide +kernel

theorem continued : narrow.run 2778 = some after2778 :=
  (Flat.replay_agrees chunk2778)

theorem tail : BlockCert after2778.state 25 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 10) (-1, -1) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C10
namespace C109

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x5c00000000000000000000000000000000000 <<< 86592) |||
    (0x8c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x8c000 <<< 87552) |||
    (0x4800000000000 <<< 87936) |||
    (0x3c0000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-3, 2), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x2000 <<< 87552),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨28,
    (0x48000004800000900000060000000000000000000000000 <<< 192) |||
    (0xf000001200000238000023000001700000 <<< 384) |||
    (0x80000000000000800000000000000000000 <<< 576),
    (-3, 2), .west⟩

theorem arrived : Flat.replay checkpoint 109 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-3, 2)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-3, 2), (-2, -3), (-2, 0),
    (-2, 1), (-2, 2), (-2, 4), (-1, -4), (-1, 0),
    (-1, 1), (-1, 2), (-1, 3), (-1, 4), (0, -4),
    (0, -2), (0, -1), (0, 0), (0, 4), (1, -3),
    (1, 4), (1, 9), (1, 11), (2, 0), (2, 3),
    (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 28) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after1526 : Walk :=
  ⟨28,
    (0x8b9b801f2cc001c6980009f0000066000000000000000000 <<< 0) |||
    (0xf02a001d82a000ce320006382001d64e002d9e2007eca400 <<< 192) |||
    (0x4640024f4e0024afa004f2000040a240026bc2001426e001 <<< 384) |||
    (0x8000003f00001e080002304000428580041 <<< 576),
    (4, -7), .west⟩

theorem chunk1526 :
    Flat.replay narrow 1526 = some after1526 := by decide +kernel

theorem continued : narrow.run 1526 = some after1526 :=
  (Flat.replay_agrees chunk1526)

theorem tail : BlockCert after1526.state 99 (2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 109) (-3, 2) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C109
namespace C26

def contact : Walk :=
  ⟨416,
    (0xa0000000000000000000 <<< 85824) |||
    (0x2e000000000000000000000000000 <<< 86208) |||
    (0x2400000000000000000000000000000000000 <<< 86592) |||
    (0x1c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-1, -3), .south⟩

def toggle : Walk :=
  ⟨416,
    (0x800000000000 <<< 85440),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨26,
    (0x38000012000005c00000500000100000000000000000000 <<< 192) |||
    (0x4000000000000400 <<< 576),
    (-1, -3), .south⟩

theorem arrived : Flat.replay checkpoint 26 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-1, -3)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -1), (-2, 0), (-2, 1),
    (-1, -3), (-1, -2), (-1, -1), (-1, 1), (0, 1),
    (1, -1), (1, 0), (1, 9), (1, 11)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 26) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after541 : Walk :=
  ⟨26,
    (0x90000154000004800005a000003000001800000000000000 <<< 0) |||
    (0x11a2000040800069a0006770002cb400093b800176e00030 <<< 192) |||
    (0x1e60000864000460800 <<< 384) |||
    (0x4000000000000400 <<< 576),
    (-6, -5), .west⟩

theorem chunk541 :
    Flat.replay narrow 541 = some after541 := by decide +kernel

theorem continued : narrow.run 541 = some after541 :=
  (Flat.replay_agrees chunk541)

theorem tail : BlockCert after541.state 0 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 26) (-1, -3) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C26
namespace C150

def contact : Walk :=
  ⟨416,
    (0x19800 <<< 85056) |||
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
    (-5, -3), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x80000000000 <<< 85440),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x4200008100008b80005e80001400001100002280001980 <<< 192) |||
    (0x2000000000002000000000000000000000000000003c00 <<< 384),
    (-5, -3), .north⟩

theorem arrived : Flat.replay checkpoint 150 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-5, -3)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-4, -4),
    (-4, -2), (-4, 1), (-4, 2), (-3, -3), (-3, 0),
    (-3, 1), (-3, 3), (-2, -1), (-2, 0), (-2, 4),
    (-1, -4), (-1, 0), (-1, 1), (-1, 4), (0, -4),
    (0, -2), (0, -1), (0, 0), (0, 4), (1, -3),
    (1, 4), (1, 9), (1, 11), (2, 0), (2, 3),
    (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after383 : Walk :=
  ⟨24,
    (0x92100064200003c0000000000000000000000000000000 <<< 0) |||
    (0xf71000f0a000b000000280003c0000c9c00163a0010510 <<< 192) |||
    (0x2000000000002000003000007e6000b790008a3800b4f8 <<< 384),
    (-3, 4), .west⟩

theorem chunk383 :
    Flat.replay narrow 383 = some after383 := by decide +kernel

theorem continued : narrow.run 383 = some after383 :=
  (Flat.replay_agrees chunk383)

theorem tail : BlockCert after383.state 103 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 150) (-5, -3) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C150
namespace C448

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
    (0xf90000000000000000000000000000000000 <<< 89088) |||
    (0x66000000000000000000000000000000000000000000 <<< 89472) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (2, 6), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x4000000000000000000000000000000000000 <<< 89088),
    (0, 0), .north⟩

theorem arrived : Flat.replay checkpoint 448 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(2, 6)] = some toggle := by decide +kernel

def after37 : Walk :=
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
    (0x9710000000000 <<< 87936) |||
    (0xb4f800000000000000000 <<< 88320) |||
    (0x2a380000000000000000000000000 <<< 88704) |||
    (0x3790000000000000000000000000000000000 <<< 89088) |||
    (0x7e6000000000000000000000000000000000000000000 <<< 89472) |||
    (0x30000 <<< 90048) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-3, 4), .west⟩

theorem chunk37 :
    Flat.replay (Shared.flip contact toggle) 37 = some after37 := by decide +kernel

theorem continued :
    (Shared.flip contact toggle).run 37 = some after37 :=
  (Flat.replay_agrees chunk37)

theorem tail : BlockCert after37.state 103 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 448) (2, 6) :=
  branchOfReplay arrived masked continued tail

#print axioms solvedBranch

end C448

end Langton.Cai7.T0
