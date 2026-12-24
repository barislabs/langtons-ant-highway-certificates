import Jobs.M7.T0.Prefix
import FastNarrow

open Langton Langton.Packed Langton.Shared
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace Langton.Cai7.T0

namespace C66

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x4400000000000000000000000000000000000 <<< 86592) |||
    (0x2c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0xc0000 <<< 87552) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (3, 1), .south⟩

def toggle : Walk :=
  ⟨416,
    (0x800000000000000000000000000000000000000000000 <<< 86976),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨46,
    (0x120000000000300000000000000000000000000000000 <<< 768) |||
    (0x5600000000008800000000009000000000024000000 <<< 960) |||
    (0x1800000 <<< 1152) |||
    (0x100000000000000000000000000000000000000 <<< 1344) |||
    (0x10000000000000 <<< 1536),
    (3, 1), .south⟩

theorem arrived : Flat.replay checkpoint 66 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(3, 1)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -3), (-2, 0), (-2, 1),
    (-1, -4), (-1, 1), (0, -4), (0, -2), (0, -1),
    (1, -3), (1, 1), (1, 9), (1, 11), (2, 0),
    (2, 2), (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 46) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after8000 : Walk :=
  ⟨46,
    (0xfa00000000cc300000000001800000000000000000000000 <<< 192) |||
    (0x1f88003c844b1b600001e5ae3f400000033844800000184d <<< 384) |||
    (0x382822004052bd888803a655cc0fa00ef88d236b001121d5 <<< 576) |||
    (0xc0f5cea009a9479ce3802305080ee9008c02f49be401470 <<< 768) |||
    (0x2642b9bbc00085763723880234fe594b70081424829ec020 <<< 960) |||
    (0x11907a1ac000dd0fd6ee800decb07e4f005419a8adb40 <<< 1152) |||
    (0x90000990d6a740003cf6150400007a7f9ba2000008f88698 <<< 1344) |||
    (0x198000b8374cc900026221a58e00057b784f280005b53c4 <<< 1536) |||
    (0x98000000071a9000000014e0e00000022b728000001a811 <<< 1728) |||
    (0x1e0000000000840000000010 <<< 1920),
    (11, -9), .south⟩

theorem chunk8000 :
    Flat.replay narrow 8000 = some after8000 := by decide +kernel

def after8990 : Walk :=
  ⟨46,
    (0xf50000000e341e0000001261680000003303c00000000006 <<< 192) |||
    (0xffb9a03c844cee038001e5b2063a000003333ed000001af2 <<< 384) |||
    (0x3835b6404032bdf7a683a7d5cdc5970efb8d264fcc1121d5 <<< 576) |||
    (0xe975cea009a9e261b8e023048e7899008c5ef4de7c01468 <<< 768) |||
    (0x2642b9bbc00085763723880234f8594b7008159ee29ec020 <<< 960) |||
    (0x11907a1ac000dd0fd6ee800decb07e4f005419a8adb40 <<< 1152) |||
    (0x90000990d6a740003cf6150400007a7f9ba2000008f88698 <<< 1344) |||
    (0x198000b8374cc900026221a58e00057b784f280005b53c4 <<< 1536) |||
    (0x98000000071a9000000014e0e00000022b728000001a811 <<< 1728) |||
    (0x1e0000000000840000000010 <<< 1920),
    (-16, -14), .south⟩

theorem chunk8990 :
    Flat.replay after8000 990 = some after8990 := by decide +kernel

theorem continued : narrow.run 8990 = some after8990 :=
  (joinAt 8990
      (Flat.replay_agrees chunk8000)
      (Flat.replay_agrees chunk8990) rfl)

theorem tail : BlockCert after8990.state 25 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 66) (3, 1) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C66
namespace C65

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x4400000000000000000000000000000000000 <<< 86592) |||
    (0x2c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x40000 <<< 87552) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (3, 2), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x80000 <<< 87552),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨36,
    (0x90000000060000000000000000000000000000000000 <<< 384) |||
    (0x3000000000b0000000110000000048000000048000 <<< 576) |||
    (0x80000000000000000080000000 <<< 960),
    (3, 2), .east⟩

theorem arrived : Flat.replay checkpoint 65 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(3, 2)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -3), (-2, 0), (-2, 1),
    (-1, -4), (-1, 1), (0, -4), (0, -2), (0, -1),
    (1, -3), (1, 1), (1, 9), (1, 11), (2, 0),
    (2, 2), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 36) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after2765 : Walk :=
  ⟨36,
    (0x40000706f8000021f3000001e60000000000000000000000 <<< 0) |||
    (0xe662000f0921c00044d148000299fa800007a06400005007 <<< 192) |||
    (0x143900002e2c4c0000951920002101c700008675f0009c <<< 384) |||
    (0x12788000016912000038b1100003e7d100001267d000 <<< 576) |||
    (0xbf64000001d4400001c8e400010ddf4000287598000219f3 <<< 768) |||
    (0xae2000000384c00000370a00000855700000cf84800000 <<< 960) |||
    (0x600000000c0000000168000000123c0000 <<< 1152),
    (-5, -9), .south⟩

theorem chunk2765 :
    Flat.replay narrow 2765 = some after2765 := by decide +kernel

theorem continued : narrow.run 2765 = some after2765 :=
  (Flat.replay_agrees chunk2765)

theorem tail : BlockCert after2765.state 103 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 65) (3, 2) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C65
namespace C319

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
    (0x74000000000000000000 <<< 88320) |||
    (0x39800000000000000000000000000 <<< 88704) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (2, 5), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x40000000000000000000000000000 <<< 88704),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨36,
    (0x58200000041a00000024c000000198000000000000000 <<< 384) |||
    (0x80000027e80000020000000000a0000000f0000000324000 <<< 576) |||
    (0x1e600000001d000000147 <<< 768) |||
    (0x80000000000000000080000000 <<< 960),
    (2, 5), .east⟩

theorem arrived : Flat.replay checkpoint 319 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(2, 5)] = some toggle := by decide +kernel

def black : List Cell := [
    (-7, 2), (-7, 3), (-6, 3), (-6, 4), (-5, -4),
    (-5, -3), (-5, 0), (-5, 2), (-5, 3), (-5, 5),
    (-4, -5), (-4, -2), (-4, 2), (-4, 3), (-4, 4),
    (-4, 5), (-3, -6), (-3, -5), (-3, -4), (-3, 0),
    (-3, 2), (-3, 4), (-2, -6), (-2, -4), (-2, -1),
    (-2, 2), (-2, 4), (-1, -2), (-1, -1), (-1, 2),
    (-1, 5), (0, -5), (0, -1), (0, 2), (0, 3),
    (0, 5), (1, -6), (1, -3), (1, -1), (1, 5),
    (1, 9), (1, 11), (2, -6), (2, -3), (2, -2),
    (2, 3), (2, 5), (3, -5), (3, -2), (3, 1),
    (3, 2), (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 36) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after1015 : Walk :=
  ⟨36,
    (0x58e00000041a00000024c000000198000000000000000 <<< 384) |||
    (0x8000005445000002a3500000180a000000e6400000324000 <<< 576) |||
    (0xa909000008c33800005b8b800001b5100000a8c400000fbf <<< 768) |||
    (0x2a38000000ce8000008e8000003e4a000006af200000 <<< 960) |||
    (0x1800000003000000005a60000004b900 <<< 1152),
    (-5, 13), .north⟩

theorem chunk1015 :
    Flat.replay narrow 1015 = some after1015 := by decide +kernel

theorem continued : narrow.run 1015 = some after1015 :=
  (Flat.replay_agrees chunk1015)

theorem tail : BlockCert after1015.state 0 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 319) (2, 5) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C319
namespace C119

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x5c00000000000000000000000000000000000 <<< 86592) |||
    (0x8e0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x84000 <<< 87552) |||
    (0x4200000000000 <<< 87936) |||
    (0x3c0000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-4, 1), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x10000000000000000000000000000000000000000000 <<< 86976),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x4200008400008f00005c00001200001200002400001800 <<< 192) |||
    (0x2000000000002000000000000000000000000000003c00 <<< 384),
    (-4, 1), .west⟩

theorem arrived : Flat.replay checkpoint 119 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-4, 1)] = some toggle := by decide +kernel

def black : List Cell := [
    (-4, 1), (-3, -2), (-3, -1), (-3, 1), (-3, 3),
    (-2, -3), (-2, 0), (-2, 1), (-2, 2), (-2, 4),
    (-1, -4), (-1, 0), (-1, 1), (-1, 4), (0, -4),
    (0, -2), (0, -1), (0, 0), (0, 4), (1, -3),
    (1, 4), (1, 9), (1, 11), (2, 0), (2, 3),
    (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after558 : Walk :=
  ⟨24,
    (0x8fd00065500003480001680000f0000060000000000000 <<< 0) |||
    (0x23f9401002000a720008ba0011c480133040124940165b8 <<< 192) |||
    (0x200000000000200000000000000000c03001804802c01c <<< 384),
    (-7, -4), .west⟩

theorem chunk558 :
    Flat.replay narrow 558 = some after558 := by decide +kernel

theorem continued : narrow.run 558 = some after558 :=
  (Flat.replay_agrees chunk558)

theorem tail : BlockCert after558.state 0 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 119) (-4, 1) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C119
namespace C348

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
    (0x704000000000000000000 <<< 88320) |||
    (0x45800000000000000000000000000 <<< 88704) |||
    (0xc00000000000000000000000000000000000 <<< 89088) |||
    (0x60000000000000000000000000000000000000000000 <<< 89472) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-4, 6), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x100000000000000000000000000000000000 <<< 89088),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x9300006600000000000000000000000000000000000000 <<< 0) |||
    (0x51e0009fa0008000000280003c0000c900016080010680 <<< 192) |||
    (0x2000000000002000000000000600000d00004580007040 <<< 384),
    (-4, 6), .north⟩

theorem arrived : Flat.replay checkpoint 348 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-4, 6)] = some toggle := by decide +kernel

def black : List Cell := [
    (-7, 2), (-7, 3), (-6, 3), (-6, 4), (-5, -4),
    (-5, -3), (-5, 0), (-5, 2), (-5, 3), (-5, 5),
    (-4, -5), (-4, -2), (-4, 2), (-4, 3), (-4, 5),
    (-4, 6), (-3, -6), (-3, -5), (-3, -4), (-3, 0),
    (-3, 2), (-3, 7), (-2, -6), (-2, -4), (-2, -1),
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

def after385 : Walk :=
  ⟨24,
    (0x8fd00065500003480001680000f0000060000000000000 <<< 0) |||
    (0x53a000825000df3000a050011c480133040124940165b8 <<< 192) |||
    (0x20000000000020000000c0000720000c70004450007200 <<< 384),
    (-7, -4), .west⟩

theorem chunk385 :
    Flat.replay narrow 385 = some after385 := by decide +kernel

theorem continued : narrow.run 385 = some after385 :=
  (Flat.replay_agrees chunk385)

theorem tail : BlockCert after385.state 0 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 348) (-4, 6) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C348
namespace C84

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x4400000000000000000000000000000000000 <<< 86592) |||
    (0x8c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0xa0000 <<< 87552) |||
    (0x6000000000000 <<< 87936) |||
    (0x300000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (0, 2), .south⟩

def toggle : Walk :=
  ⟨416,
    (0x10000 <<< 87552),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x600000b000008c00004400001200001200002400001800 <<< 192) |||
    (0x2000000000002000000000000000000000000000003000 <<< 384),
    (0, 2), .south⟩

theorem arrived : Flat.replay checkpoint 84 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(0, 2)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -3), (-2, 0), (-2, 1),
    (-1, -4), (-1, 1), (0, -4), (0, -2), (0, -1),
    (0, 2), (0, 4), (1, -3), (1, 2), (1, 3),
    (1, 4), (1, 9), (1, 11), (2, 0), (2, 3),
    (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after226 : Walk :=
  ⟨24,
    (0x5900007e200044400041c00025200019200002400001800 <<< 192) |||
    (0x200000000001a00003000005a60004b90002a38000ce80 <<< 384),
    (1, 5), .north⟩

theorem chunk226 :
    Flat.replay narrow 226 = some after226 := by decide +kernel

theorem continued : narrow.run 226 = some after226 :=
  (Flat.replay_agrees chunk226)

theorem tail : BlockCert after226.state 0 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 84) (0, 2) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C84

end Langton.Cai7.T0
