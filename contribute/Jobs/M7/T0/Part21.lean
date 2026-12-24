import Jobs.M7.T0.Prefix
import FastNarrow

open Langton Langton.Packed Langton.Shared
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace Langton.Cai7.T0

namespace C274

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
    (0x3f0000000000000000000 <<< 88320) |||
    (0x1800000000000000000000000000 <<< 88704) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-5, 3), .south⟩

def toggle : Walk :=
  ⟨416,
    (0x80000000000 <<< 87936),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨58,
    (0x100000000000083400000000000126000000000000330000 <<< 1344) |||
    (0x1400000000000078000000000000648000000000002c <<< 1536) |||
    (0x830000000000004400000000000010f000000000 <<< 1728) |||
    (0x30000000000001f80000 <<< 1920) |||
    (0x4000000000000000000000000000000 <<< 2112) |||
    (0x400000000000 <<< 2304),
    (-5, 3), .south⟩

theorem arrived : Flat.replay checkpoint 274 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-5, 3)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-5, 3),
    (-5, 5), (-4, -5), (-4, -2), (-4, 1), (-4, 3),
    (-4, 4), (-4, 5), (-3, -6), (-3, -5), (-3, -4),
    (-3, 0), (-3, 1), (-3, 4), (-2, -6), (-2, -4),
    (-2, -1), (-2, 1), (-2, 4), (-1, -2), (-1, -1),
    (-1, 2), (-1, 4), (0, -5), (0, -1), (0, 4),
    (1, -6), (1, -3), (1, -1), (1, 4), (1, 9),
    (1, 11), (2, -6), (2, -3), (2, -2), (2, 3),
    (3, -5), (3, -2), (3, 1), (3, 2), (4, -4),
    (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 58) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after6337 : Walk :=
  ⟨58,
    (0x3e5800000000000e340000000000013e000000000000330 <<< 192) |||
    (0x16f4c3000000000fd60000000000045d0000000000 <<< 384) |||
    (0x8bf4000001261840160000003013cdb7000000003d5ffe00 <<< 576) |||
    (0xa040fb300000004386ad908000003e60c0b69000000e2340 <<< 768) |||
    (0x74acac600000003ddc9e5800000001ded7860000000 <<< 960) |||
    (0xe700000000b8467d400000007de94f600000001e40ab7800 <<< 1152) |||
    (0x4213c040000008abfde4100000013a06d1c40000003184f7 <<< 1344) |||
    (0x10104a8180000006c01fa7a0000000bc61c75200000033 <<< 1536) |||
    (0x1000000449724464000000db4ddf3d00000010930e7b8000 <<< 1728) |||
    (0x850d08000002128ef10a00000054511b1c40000019091163 <<< 1920) |||
    (0x19900e042000000c11c3881c00000589284387000001185 <<< 2112) |||
    (0x780000000000402100f00000 <<< 2304),
    (-6, -21), .west⟩

theorem chunk6337 :
    Flat.replay narrow 6337 = some after6337 := by decide +kernel

theorem continued : narrow.run 6337 = some after6337 :=
  (Flat.replay_agrees chunk6337)

theorem tail : BlockCert after6337.state 99 (2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 274) (-5, 3) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C274
namespace C22

def contact : Walk :=
  ⟨416,
    (0x60000000000000000000 <<< 85824) |||
    (0x28000000000000000000000000000 <<< 86208) |||
    (0x2400000000000000000000000000000000000 <<< 86592) |||
    (0x1c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-3, -1), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x2000000000000000000000000000 <<< 86208),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨48,
    (0x2a00000000000600000000000000000000000000000 <<< 960) |||
    (0x1c00000000002400000 <<< 1152) |||
    (0x2000000000000000000000002000000000000000000 <<< 1536),
    (-3, -1), .north⟩

theorem arrived : Flat.replay checkpoint 22 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-3, -1)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -2), (-2, 0), (-2, 1),
    (-1, -1), (-1, 1), (0, 1), (1, -1), (1, 0),
    (1, 9), (1, 11)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 48) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after4474 : Walk :=
  ⟨48,
    (0x3c000000000018000000000000000000000000000 <<< 0) |||
    (0xe7e40000000007540000000000d200000000005a000 <<< 192) |||
    (0xea0af80000005181a400000030567e000000054fce000 <<< 384) |||
    (0x3abc7480000011d287c000000c325dc000000aab968000 <<< 576) |||
    (0x13efc28000001cc2ea400000025abb400000242bf78000 <<< 768) |||
    (0x20786ab400001393763c00000c72911c00000095c048000 <<< 960) |||
    (0x165bc35c00002030fc10000027305750000022f2d41c000 <<< 1152) |||
    (0x380125eff0001227127c20000c2d09c6c00000ac50b04000 <<< 1344) |||
    (0x24fe27c00000a08561cc000018c84b720002fb055dc7000 <<< 1536) |||
    (0x1c800000000039f0cf0000005089908000007758c1c0000 <<< 1728) |||
    (0x3000000000 <<< 1920),
    (-6, -16), .north⟩

theorem chunk4474 :
    Flat.replay narrow 4474 = some after4474 := by decide +kernel

theorem continued : narrow.run 4474 = some after4474 :=
  (Flat.replay_agrees chunk4474)

theorem tail : BlockCert after4474.state 99 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 22) (-3, -1) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C22
namespace C365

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
    (0xf80000000000000000000000000000000000 <<< 89088) |||
    (0x60000000000000000000000000000000000000000000 <<< 89472) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-7, 6), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x20000000000000000000000000000000000 <<< 89088),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨42,
    (0x83400000001260000000033000000000000000000 <<< 576) |||
    (0x1000000000001400000000780000000064800000002c10 <<< 768) |||
    (0xd000000008c8000000038800000000a3c00000004fd00000 <<< 960) |||
    (0x4000000000000000000000c0000000007 <<< 1152) |||
    (0x400000 <<< 1344),
    (-7, 6), .west⟩

theorem arrived : Flat.replay checkpoint 365 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-7, 6)] = some toggle := by decide +kernel

def black : List Cell := [
    (-7, 2), (-7, 3), (-7, 6), (-6, 3), (-6, 5),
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
  Narrow.sameState (w := 416) (v := 42) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after2015 : Walk :=
  ⟨42,
    (0xc9c00000000180000000000000000000000000000000000 <<< 384) |||
    (0x7920000000a7dc000000388500000004938000000 <<< 576) |||
    (0x808689000023f26e400005ec4b200000f5b3b000000140a <<< 768) |||
    (0xd000000171558000000200c800003db371000011634a4000 <<< 960) |||
    (0x94e72880001fd310f000026c1cd400006b3b1800000a24 <<< 1152) |||
    (0x24000000a9fe80000027cc6000001cccbbe00007e71c0400 <<< 1344) |||
    (0x60000000003c00000000169860000004bf <<< 1536),
    (8, 12), .south⟩

theorem chunk2015 :
    Flat.replay narrow 2015 = some after2015 := by decide +kernel

theorem continued : narrow.run 2015 = some after2015 :=
  (Flat.replay_agrees chunk2015)

theorem tail : BlockCert after2015.state 99 (2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 365) (-7, 6) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C365
namespace C185

def contact : Walk :=
  ⟨416,
    (0x4600000000000000000000000000000000000 <<< 84096) |||
    (0x530000000000000000000000000000000000000000000 <<< 84480) |||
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
    (1, -6), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x2000000000000000000000000000000000000 <<< 84096),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x5300006600000000000000000000000000000000000000 <<< 0) |||
    (0x4200008100008b80005e80001400001100000880002680 <<< 192) |||
    (0x2000000000002000000000000000000000000000003c00 <<< 384),
    (1, -6), .west⟩

theorem arrived : Flat.replay checkpoint 185 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(1, -6)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-4, -5),
    (-4, -2), (-4, 1), (-4, 2), (-3, -6), (-3, -5),
    (-3, -4), (-3, 0), (-3, 1), (-3, 3), (-2, -6),
    (-2, -4), (-2, -1), (-2, 0), (-2, 4), (-1, -3),
    (-1, 0), (-1, 1), (-1, 4), (0, -5), (0, -2),
    (0, -1), (0, 0), (0, 4), (1, -6), (1, -4),
    (1, 4), (1, 9), (1, 11), (2, -6), (2, -5),
    (2, 0), (2, 3), (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after488 : Walk :=
  ⟨24,
    (0xdb00012e000108000a44000e3400049800033000000000 <<< 0) |||
    (0xf71000f0a000b000036280063c000b4900094080043680 <<< 192) |||
    (0x2000000000002000003000007e6000b790008a3800b4f8 <<< 384),
    (-3, 4), .west⟩

theorem chunk488 :
    Flat.replay narrow 488 = some after488 := by decide +kernel

theorem continued : narrow.run 488 = some after488 :=
  (Flat.replay_agrees chunk488)

theorem tail : BlockCert after488.state 103 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 185) (1, -6) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C185
namespace C164

def contact : Walk :=
  ⟨416,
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
    (-2, -6), .south⟩

def toggle : Walk :=
  ⟨416,
    (0x400000000000000000000000000000000000 <<< 84096),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x500000400000000000000000000000000000000000000 <<< 0) |||
    (0x4200008100008b80005e80001400001100002080001a80 <<< 192) |||
    (0x2000000000002000000000000000000000000000003c00 <<< 384),
    (-2, -6), .south⟩

theorem arrived : Flat.replay checkpoint 164 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-2, -6)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-4, -5),
    (-4, -2), (-4, 1), (-4, 2), (-3, -4), (-3, 0),
    (-3, 1), (-3, 3), (-2, -6), (-2, -5), (-2, -1),
    (-2, 0), (-2, 4), (-1, -4), (-1, 0), (-1, 1),
    (-1, 4), (0, -4), (0, -2), (0, -1), (0, 0),
    (0, 4), (1, -3), (1, 4), (1, 9), (1, 11),
    (2, 0), (2, 3), (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after389 : Walk :=
  ⟨24,
    (0x108002fe8003810001200000c000000000000000000000 <<< 0) |||
    (0xf71000f0a000b000006280003c00002d0000588000c480 <<< 192) |||
    (0x2000000000002000003000007e6000b790008a3800b4f8 <<< 384),
    (-3, 4), .west⟩

theorem chunk389 :
    Flat.replay narrow 389 = some after389 := by decide +kernel

theorem continued : narrow.run 389 = some after389 :=
  (Flat.replay_agrees chunk389)

theorem tail : BlockCert after389.state 103 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 164) (-2, -6) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C164
namespace C204

def contact : Walk :=
  ⟨416,
    (0x6600000000000000000000000000000000000 <<< 84096) |||
    (0x930000000000000000000000000000000000000000000 <<< 84480) |||
    (0x1c6800 <<< 85056) |||
    (0x14880000000000 <<< 85440) |||
    (0x110000000000000000000 <<< 85824) |||
    (0x14000000000000000000000000000 <<< 86208) |||
    (0x5e80000000000000000000000000000000000 <<< 86592) |||
    (0x8b8000000000000000000000000000000000000000000 <<< 86976) |||
    (0x81000 <<< 87552) |||
    (0x4200000000000 <<< 87936) |||
    (0x3c0000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (2, -2), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x400000000000000000000 <<< 85824),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x9300006600000000000000000000000000000000000000 <<< 0) |||
    (0x4200008100008b80005e8000140000510001488001c680 <<< 192) |||
    (0x2000000000002000000000000000000000000000003c00 <<< 384),
    (2, -2), .north⟩

theorem arrived : Flat.replay checkpoint 204 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(2, -2)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-4, -5),
    (-4, -2), (-4, 1), (-4, 2), (-3, -6), (-3, -5),
    (-3, -4), (-3, 0), (-3, 1), (-3, 3), (-2, -6),
    (-2, -4), (-2, -1), (-2, 0), (-2, 4), (-1, -3),
    (-1, 0), (-1, 1), (-1, 4), (0, -5), (0, -2),
    (0, -1), (0, 0), (0, 4), (1, -6), (1, 4),
    (1, 9), (1, 11), (2, -6), (2, -4), (2, -3),
    (2, -2), (2, 0), (2, 3), (3, -5), (3, -4),
    (3, 1), (3, 2), (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after269 : Walk :=
  ⟨24,
    (0x9300006600000000000000000000000000000000000000 <<< 0) |||
    (0xf71000f0a000b000000280003c0000490001608001c680 <<< 192) |||
    (0x2000000000002000003000007e6000b790008a3800b4f8 <<< 384),
    (-3, 4), .west⟩

theorem chunk269 :
    Flat.replay narrow 269 = some after269 := by decide +kernel

theorem continued : narrow.run 269 = some after269 :=
  (Flat.replay_agrees chunk269)

theorem tail : BlockCert after269.state 103 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 204) (2, -2) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C204

end Langton.Cai7.T0
