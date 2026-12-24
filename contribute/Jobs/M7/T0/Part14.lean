import Jobs.M7.T0.Prefix
import FastNarrow

open Langton Langton.Packed Langton.Shared
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace Langton.Cai7.T0

namespace C367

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
    (0x62000000000000000000000000000000000000000000 <<< 89472) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-6, 7), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x4000000000000000000000000000000000000000000 <<< 89472),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨60,
    (0x24c000000000000198000000000000000000000000000000 <<< 1344) |||
    (0x32400000000000058200000000000041a000000000000 <<< 1536) |||
    (0x20000000000000000a0000000000000f0000000000 <<< 1728) |||
    (0x1c400000000000014780000000000027e800000 <<< 1920) |||
    (0x1980000000000003e800000000000119000 <<< 2112) |||
    (0x80000000000000000000000000000080000000000000000 <<< 2304),
    (-6, 7), .east⟩

theorem arrived : Flat.replay checkpoint 367 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-6, 7)] = some toggle := by decide +kernel

def black : List Cell := [
    (-7, 2), (-7, 3), (-7, 6), (-7, 7), (-6, 3),
    (-6, 5), (-6, 7), (-5, -4), (-5, -3), (-5, 0),
    (-5, 2), (-5, 3), (-5, 6), (-4, -5), (-4, -2),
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
  Narrow.sameState (w := 416) (v := 60) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after8000 : Walk :=
  ⟨60,
    (0x800000000000003000000000000000000000000000000000 <<< 192) |||
    (0x1128000000005a01ca4000000000c009b400000000180061 <<< 384) |||
    (0x377d4dc00000083cd03cb40000004d14017a0000000331e0 <<< 576) |||
    (0x861b8de5c000000824f06b8800000082a8fca0800000086 <<< 768) |||
    (0x2f0243b898000002138f7d080000009cca2f5dc00000 <<< 960) |||
    (0xf40000108235db31e00001e21b9053da000008a3117018c0 <<< 1152) |||
    (0xf2b66000001ca44d42e700000457b78ddcd00000111c7106 <<< 1344) |||
    (0x5f4e091d8000033fcd6e86b00000092a5c08fc0000040d5c <<< 1536) |||
    (0x11c042240080000271a18bf59c000026df79d4474000023 <<< 1728) |||
    (0x2210d2be5f4000020b60bb1b1e0000107e7d4701a000 <<< 1920) |||
    (0x426000000000a235ac00000fc006648600000133982e1730 <<< 2112) |||
    (0x2866420000000012ccb01000000000aa719d000000000ab2 <<< 2304) |||
    (0x60000000000000090033c000000001 <<< 2496),
    (-4, -9), .east⟩

theorem chunk8000 :
    Flat.replay narrow 8000 = some after8000 := by decide +kernel

def after8463 : Walk :=
  ⟨60,
    (0x660000000000000000000000000000000000000 <<< 0) |||
    (0x100000000001f28d00000000001c686000000000009f0c00 <<< 192) |||
    (0x1f58000000005a007c4000000000c05792000000001808a3 <<< 384) |||
    (0x377c1b400000083cd0284e0000004d1401b3a000000331e0 <<< 576) |||
    (0x861b8defc000000824f06ad000000082a8fcc2000000086 <<< 768) |||
    (0x2f0243a118000002138f7d700000009cca2f6dc00000 <<< 960) |||
    (0xf40000108235db71e00001e21b9055da000008a3117028c0 <<< 1152) |||
    (0xf2b66000001ca44d42e700000457b78ddcd00000111c7106 <<< 1344) |||
    (0x5f4e091d8000033fcd6e86b00000092a5c08fc0000040d5c <<< 1536) |||
    (0x11c042240080000271a18bf59c000026df79d4474000023 <<< 1728) |||
    (0x2210d2be5f4000020b60bb1b1e0000107e7d4701a000 <<< 1920) |||
    (0x426000000000a235ac00000fc006648600000133982e1730 <<< 2112) |||
    (0x2866420000000012ccb01000000000aa719d000000000ab2 <<< 2304) |||
    (0x60000000000000090033c000000001 <<< 2496),
    (-1, -25), .south⟩

theorem chunk8463 :
    Flat.replay after8000 463 = some after8463 := by decide +kernel

theorem continued : narrow.run 8463 = some after8463 :=
  (joinAt 8463
      (Flat.replay_agrees chunk8000)
      (Flat.replay_agrees chunk8463) rfl)

theorem tail : BlockCert after8463.state 102 (2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 367) (-6, 7) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C367
namespace C69

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x4400000000000000000000000000000000000 <<< 86592) |||
    (0xec0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x80000 <<< 87552) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (1, 2), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x20000 <<< 87552),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨52,
    (0x48000000000004800000000000900000000000060000 <<< 1152) |||
    (0x28000000000003b000000000001100000000 <<< 1344) |||
    (0x800000000000000000000000000000 <<< 1728) |||
    (0x80000000 <<< 1920),
    (1, 2), .west⟩

theorem arrived : Flat.replay checkpoint 69 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(1, 2)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -3), (-2, 0), (-2, 1),
    (-1, -4), (-1, 1), (0, -4), (0, -2), (0, -1),
    (1, -3), (1, 1), (1, 2), (1, 9), (1, 11),
    (2, 0), (2, 1), (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 52) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after2851 : Walk :=
  ⟨52,
    (0x804000000000040800000000003f0000000000000 <<< 960) |||
    (0x2826800000000070c800000000004680000000000a44000 <<< 1152) |||
    (0x2880000001e5d3e8000000091c5f0000000045d560000000 <<< 1344) |||
    (0x1053d8800000008c720800000003a9108000000155f <<< 1536) |||
    (0x290d8800000016814080000001fa21080000001165bf80 <<< 1728) |||
    (0x8eb0000000130c130000000173924000000008a3d8000000 <<< 1920) |||
    (0x1683c7400000028c12f00000002350828000000136 <<< 2112) |||
    (0x8ea00000000002ae33000000002bcbc8000000029091c <<< 2304) |||
    (0x600000000000c90000000000163e00000000011110000000 <<< 2496) |||
    (0x6 <<< 2688),
    (-2, 18), .north⟩

theorem chunk2851 :
    Flat.replay narrow 2851 = some after2851 := by decide +kernel

theorem continued : narrow.run 2851 = some after2851 :=
  (Flat.replay_agrees chunk2851)

theorem tail : BlockCert after2851.state 0 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 69) (1, 2) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C69
namespace C260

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
    (0x4100000000000 <<< 87936) |||
    (0x3c0000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-4, 4), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x10000000000000000000 <<< 88320),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨28,
    (0xf000003240000582000041a000024c00001980000000000 <<< 192) |||
    (0xf40000104000022c000021e000000a0000 <<< 384) |||
    (0x80000000000000800000000000000000000 <<< 576),
    (-4, 4), .north⟩

theorem arrived : Flat.replay checkpoint 260 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-4, 4)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-4, -5),
    (-4, -2), (-4, 1), (-4, 2), (-4, 3), (-4, 4),
    (-3, -6), (-3, -5), (-3, -4), (-3, 0), (-3, 1),
    (-3, 2), (-2, -6), (-2, -4), (-2, -1), (-2, 1),
    (-2, 4), (-1, -2), (-1, -1), (-1, 2), (-1, 4),
    (0, -5), (0, -1), (0, 4), (1, -6), (1, -3),
    (1, -1), (1, 4), (1, 9), (1, 11), (2, -6),
    (2, -3), (2, -2), (2, 3), (3, -5), (3, -2),
    (3, 1), (3, 2), (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 28) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after1524 : Walk :=
  ⟨28,
    (0x3cc3800cc900000060000000000000000000000000000000 <<< 0) |||
    (0x1a9a01f890a00a603c0165f8c01f54e203e7672038d75401 <<< 192) |||
    (0x4240058f0e00422be01c0e8403788f405c6b120402372031 <<< 384) |||
    (0x8000000000000080000000000019818003e <<< 576),
    (4, -6), .south⟩

theorem chunk1524 :
    Flat.replay narrow 1524 = some after1524 := by decide +kernel

theorem continued : narrow.run 1524 = some after1524 :=
  (Flat.replay_agrees chunk1524)

theorem tail : BlockCert after1524.state 102 (2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 260) (-4, 4) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C260
namespace C56

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x1400000000000000000000000000000000000 <<< 86592) |||
    (0x7c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (2, 0), .south⟩

def toggle : Walk :=
  ⟨416,
    (0x4000000000000000000000000000000000000 <<< 86592),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x7c00005400001200001200002400001800 <<< 192) |||
    (0x2000000000002000000000000000000000000000000000 <<< 384),
    (2, 0), .south⟩

theorem arrived : Flat.replay checkpoint 56 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(2, 0)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -3), (-2, 0), (-2, 1),
    (-1, -4), (-1, 1), (0, -4), (0, -2), (0, -1),
    (0, 0), (0, 1), (1, -3), (1, 1), (1, 9),
    (1, 11), (2, 0), (2, 1)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after485 : Walk :=
  ⟨24,
    (0x9300006600000000000000000000000000000000000000 <<< 0) |||
    (0x3971003c0a002900001628000cc0000c900016080010680 <<< 192) |||
    (0x200000000000200000c000012660027f9002223802dcf8 <<< 384),
    (-3, 4), .west⟩

theorem chunk485 :
    Flat.replay narrow 485 = some after485 := by decide +kernel

theorem continued : narrow.run 485 = some after485 :=
  (Flat.replay_agrees chunk485)

theorem tail : BlockCert after485.state 103 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 56) (2, 0) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C56
namespace C183

def contact : Walk :=
  ⟨416,
    (0x600000000000000000000000000000000000 <<< 84096) |||
    (0x130000000000000000000000000000000000000000000 <<< 84480) |||
    (0x26800 <<< 85056) |||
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
    (2, -5), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x400000000000000000000000000000000000000000000 <<< 84480),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x5300000600000000000000000000000000000000000000 <<< 0) |||
    (0x4200008100008b80005e80001400001100000880002680 <<< 192) |||
    (0x2000000000002000000000000000000000000000003c00 <<< 384),
    (2, -5), .east⟩

theorem arrived : Flat.replay checkpoint 183 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(2, -5)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-4, -5),
    (-4, -2), (-4, 1), (-4, 2), (-3, -6), (-3, -5),
    (-3, -4), (-3, 0), (-3, 1), (-3, 3), (-2, -6),
    (-2, -4), (-2, -1), (-2, 0), (-2, 4), (-1, -3),
    (-1, 0), (-1, 1), (-1, 4), (0, -5), (0, -2),
    (0, -1), (0, 0), (0, 4), (1, -4), (1, 4),
    (1, 9), (1, 11), (2, -5), (2, 0), (2, 3),
    (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after386 : Walk :=
  ⟨24,
    (0x44b00040e0002100001e000000000000000000000000000 <<< 0) |||
    (0xf71000f0a000b00000028001bc00024900046080040680 <<< 192) |||
    (0x2000000000002000003000007e6000b790008a3800b4f8 <<< 384),
    (-3, 4), .west⟩

theorem chunk386 :
    Flat.replay narrow 386 = some after386 := by decide +kernel

theorem continued : narrow.run 386 = some after386 :=
  (Flat.replay_agrees chunk386)

theorem tail : BlockCert after386.state 103 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 183) (2, -5) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C183
namespace C7

def contact : Walk :=
  ⟨416,
    (0x30000000000000000000000000000 <<< 86208) |||
    (0x2800000000000000000000000000000000000 <<< 86592) |||
    (0xc0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (0, 1), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x100000000000000000000000000000000000000000000 <<< 86976),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x1c00002800003000000000000000000000 <<< 192) |||
    (0x2000000000002000000000000000000000000000000000 <<< 384),
    (0, 1), .east⟩

theorem arrived : Flat.replay checkpoint 7 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(0, 1)] = some toggle := by decide +kernel

def black : List Cell := [
    (-2, 1), (-1, 0), (-1, 1), (0, -1), (0, 1),
    (1, -1), (1, 0), (1, 9), (1, 11)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after262 : Walk :=
  ⟨24,
    (0x2d000024e00032400031400031200005a00000c0000180 <<< 192) |||
    (0x2000000000002000000000001e600024900046380047e8 <<< 384),
    (-5, 2), .west⟩

theorem chunk262 :
    Flat.replay narrow 262 = some after262 := by decide +kernel

theorem continued : narrow.run 262 = some after262 :=
  (Flat.replay_agrees chunk262)

theorem tail : BlockCert after262.state 0 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 7) (0, 1) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C7

end Langton.Cai7.T0
