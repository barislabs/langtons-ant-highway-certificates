import Jobs.M7.T0.Prefix
import FastNarrow

open Langton Langton.Packed Langton.Shared
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace Langton.Cai7.T0

namespace C450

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
    (0xcf90000000000000000000000000000000000 <<< 89088) |||
    (0x66000000000000000000000000000000000000000000 <<< 89472) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (3, 5), .south⟩

def toggle : Walk :=
  ⟨416,
    (0x80000000000000000000000000000 <<< 88704),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨58,
    (0x100000000000083400000000000126000000000000330000 <<< 1344) |||
    (0x1400000000000078000000000000648000000000002c <<< 1536) |||
    (0x1ee20000000000078500000000000160000000000 <<< 1728) |||
    (0xc0000000000067c8000000000017c700000000000587c000 <<< 1920) |||
    (0x400000000000000000000000000000c <<< 2112) |||
    (0x400000000000 <<< 2304),
    (3, 5), .south⟩

theorem arrived : Flat.replay checkpoint 450 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(3, 5)] = some toggle := by decide +kernel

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
    (3, 5), (3, 6), (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 58) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after8000 : Walk :=
  ⟨58,
    (0xf33030000000000000180000000000000000000000000 <<< 960) |||
    (0xbc08140000000020361780000000042725a000000 <<< 1152) |||
    (0x5648000000038f484c000000003fdaa20000000018498900 <<< 1344) |||
    (0x30e8666f00000002de8f88c0000000f2b974900000001487 <<< 1536) |||
    (0x3fe5634a2e00000e0a4b89d70000012a15ab20000000 <<< 1728) |||
    (0x5910600002375ea8fd800000c16e9a3f10000044a86df314 <<< 1920) |||
    (0xe3cd9268e200002ad6447cb640000a3d3e609220000f4ade <<< 2112) |||
    (0x40002e45d561e600000278f818005000091d2fcc69900003 <<< 2304) |||
    (0xdc24c0002b507be36d48000980ea8d6f870002cd5d8cc6df <<< 2496) |||
    (0x40008f430000088bb01021800004007a0133e00001080248 <<< 2688) |||
    (0x32400c0300000019380601200000838a02c0f400003e <<< 2880) |||
    (0x600000000 <<< 3072),
    (-27, 7), .south⟩

theorem chunk8000 :
    Flat.replay narrow 8000 = some after8000 := by decide +kernel

def after8704 : Walk :=
  ⟨58,
    (0xf33330000000000000180000000000000000000000000 <<< 960) |||
    (0xbc09358000000020361780000000042725a000000 <<< 1152) |||
    (0x49da000000038f455a000000003fd9c8a00000001849a3b0 <<< 1344) |||
    (0x30e86567ec000002de8f10c8000000f2b948000000001487 <<< 1536) |||
    (0x3fe5633f3bc0000e0a4bdbcad000012a15b8a2980000 <<< 1728) |||
    (0x585b1a0002375ea88dbb0000c16e9a3b43800044a86d3498 <<< 1920) |||
    (0xe3cd92695200002ad6447fce40000a3d3e610888000f4ade <<< 2112) |||
    (0x40002e45d561e600000278f818065000091d2fcc6a500003 <<< 2304) |||
    (0xdc24c0002b507be36d48000980ea8d6f870002cd5d8cc6df <<< 2496) |||
    (0x40008f430000088bb01021800004007a0133e00001080248 <<< 2688) |||
    (0x32400c0300000019380601200000838a02c0f400003e <<< 2880) |||
    (0x600000000 <<< 3072),
    (-13, -7), .south⟩

theorem chunk8704 :
    Flat.replay after8000 704 = some after8704 := by decide +kernel

theorem continued : narrow.run 8704 = some after8704 :=
  (joinAt 8704
      (Flat.replay_agrees chunk8000)
      (Flat.replay_agrees chunk8704) rfl)

theorem tail : BlockCert after8704.state 31 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 450) (3, 5) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C450
namespace C35

def contact : Walk :=
  ⟨416,
    (0x400000000000 <<< 85440) |||
    (0xa0000000000000000000 <<< 85824) |||
    (0x22000000000000000000000000000 <<< 86208) |||
    (0x2400000000000000000000000000000000000 <<< 86592) |||
    (0x1c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (0, -3), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x1000000000000 <<< 85440),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨34,
    (0x440000000500000002800000000000000000000000000 <<< 384) |||
    (0x38000000120000 <<< 576) |||
    (0x4000000000000000000000000000000000 <<< 768) |||
    (0x400 <<< 960),
    (0, -3), .east⟩

theorem arrived : Flat.replay checkpoint 35 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(0, -3)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -3), (-2, 0), (-2, 1),
    (-1, -2), (-1, 1), (0, -3), (0, 1), (1, -1),
    (1, 0), (1, 9), (1, 11)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 34) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after2778 : Walk :=
  ⟨34,
    (0x470c0001106a000022050000079380000009000000018000 <<< 0) |||
    (0x1430440001ccfec00290e7a800e13c060012e47680035 <<< 192) |||
    (0xedc0240023132d00c94b8180624090c02dd9e3000906d8 <<< 384) |||
    (0x42c7001f688f40252912001913f57005e46fc80082a18a0 <<< 576) |||
    (0x438000032fa0000189000000be880cc0244e064805d <<< 768) |||
    (0x60000000640 <<< 960),
    (-13, 2), .west⟩

theorem chunk2778 :
    Flat.replay narrow 2778 = some after2778 := by decide +kernel

theorem continued : narrow.run 2778 = some after2778 :=
  (Flat.replay_agrees chunk2778)

theorem tail : BlockCert after2778.state 0 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 35) (0, -3) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C35
namespace C366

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
    (0x46400000000000000000000000000 <<< 88704) |||
    (0xfa0000000000000000000000000000000000 <<< 89088) |||
    (0x60000000000000000000000000000000000000000000 <<< 89472) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-7, 7), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x2000000000000000000000000000000000000000000 <<< 89472),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨34,
    (0x78000000648000002c100000083400000126000000330 <<< 384) |||
    (0x8c800000388000000a3c000004fd00000100000000014000 <<< 576) |||
    (0x400000000000000000c40000007d000000 <<< 768) |||
    (0x400 <<< 960),
    (-7, 7), .north⟩

theorem arrived : Flat.replay checkpoint 366 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-7, 7)] = some toggle := by decide +kernel

def black : List Cell := [
    (-7, 2), (-7, 3), (-7, 6), (-7, 7), (-6, 3),
    (-6, 5), (-5, -4), (-5, -3), (-5, 0), (-5, 2),
    (-5, 3), (-5, 6), (-4, -5), (-4, -2), (-4, 2),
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
  Narrow.sameState (w := 416) (v := 34) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after1142 : Walk :=
  ⟨34,
    (0x2d0000000780000000c00000000000000000000000000000 <<< 192) |||
    (0x781be20008c3070002d1848000892ca00013fca4000333 <<< 384) |||
    (0x62d9c000487fe0003826e8000e859480017f8470014f617c <<< 576) |||
    (0x678000003910c000178fc8000435410000892740000 <<< 768) |||
    (0x400 <<< 960),
    (-12, -2), .south⟩

theorem chunk1142 :
    Flat.replay narrow 1142 = some after1142 := by decide +kernel

theorem continued : narrow.run 1142 = some after1142 :=
  (Flat.replay_agrees chunk1142)

theorem tail : BlockCert after1142.state 103 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 366) (-7, 7) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C366
namespace C284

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
    (0x4080000000000 <<< 87936) |||
    (0x3e4000000000000000000 <<< 88320) |||
    (0x1800000000000000000000000000 <<< 88704) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-6, 2), .south⟩

def toggle : Walk :=
  ⟨416,
    (0x400 <<< 87552),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨34,
    (0x78000000648000002c100000083400000126000000330 <<< 384) |||
    (0x30000001f2000000810000004420000010f000000014000 <<< 576) |||
    (0x4000000000000000000000000000000000 <<< 768) |||
    (0x400 <<< 960),
    (-6, 2), .south⟩

theorem arrived : Flat.replay checkpoint 284 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-6, 2)] = some toggle := by decide +kernel

def black : List Cell := [
    (-6, 2), (-6, 4), (-5, -4), (-5, -3), (-5, 0),
    (-5, 1), (-5, 3), (-5, 5), (-4, -5), (-4, -2),
    (-4, 1), (-4, 5), (-3, -6), (-3, -5), (-3, -4),
    (-3, 0), (-3, 1), (-3, 4), (-2, -6), (-2, -4),
    (-2, -1), (-2, 1), (-2, 4), (-1, -2), (-1, -1),
    (-1, 2), (-1, 4), (0, -5), (0, -1), (0, 4),
    (1, -6), (1, -3), (1, -1), (1, 4), (1, 9),
    (1, 11), (2, -6), (2, -3), (2, -2), (2, 3),
    (3, -5), (3, -2), (3, 1), (3, 2), (4, -4),
    (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 34) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after841 : Walk :=
  ⟨34,
    (0x79fa40006482d0002c10780008340c000126000000330 <<< 384) |||
    (0x689f00005af720001f2b7c0007b6270001624480000186a0 <<< 576) |||
    (0xc0000426480002eac700008b1f400011e2000004c2480001 <<< 768) |||
    (0x1800000001cc <<< 960),
    (-11, 2), .west⟩

theorem chunk841 :
    Flat.replay narrow 841 = some after841 := by decide +kernel

theorem continued : narrow.run 841 = some after841 :=
  (Flat.replay_agrees chunk841)

theorem tail : BlockCert after841.state 100 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 284) (-6, 2) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C284
namespace C103

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x5c00000000000000000000000000000000000 <<< 86592) |||
    (0x8c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x88000 <<< 87552) |||
    (0x4000000000000 <<< 87936) |||
    (0x300000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-2, 3), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x400000000000 <<< 87936),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x4400008800008c00005c00001200001200002400001800 <<< 192) |||
    (0x2000000000002000000000000000000000000000003000 <<< 384),
    (-2, 3), .west⟩

theorem arrived : Flat.replay checkpoint 103 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-2, 3)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -3), (-2, 0), (-2, 1),
    (-2, 3), (-1, -4), (-1, 0), (-1, 1), (-1, 2),
    (0, -4), (0, -2), (0, -1), (0, 0), (0, 4),
    (1, -3), (1, 4), (1, 9), (1, 11), (2, 0),
    (2, 3), (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after355 : Walk :=
  ⟨24,
    (0x9300006600000000000000000000000000000000000000 <<< 0) |||
    (0x7420000c50017d7801c2e80093c0006c900016080010680 <<< 192) |||
    (0x200000000001a00003c00005a00004800002a800024000 <<< 384),
    (3, 3), .north⟩

theorem chunk355 :
    Flat.replay narrow 355 = some after355 := by decide +kernel

theorem continued : narrow.run 355 = some after355 :=
  (Flat.replay_agrees chunk355)

theorem tail : BlockCert after355.state 103 (2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 103) (-2, 3) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C103

end Langton.Cai7.T0
