import Jobs.M7.T0.Prefix
import FastNarrow

open Langton Langton.Packed Langton.Shared
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace Langton.Cai7.T0

namespace C327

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
    (0x41800000000000000000000000000 <<< 88704) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-2, 5), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x4000000000000000000000000000 <<< 88704),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨72,
    (0x9300000000000000006600000000000000000000 <<< 2112) |||
    (0xc900000000000000016080000000000000010680000000 <<< 2304) |||
    (0x280000000000000003c00000000000000 <<< 2496) |||
    (0x51e0000000000000009fa0000000000000008000 <<< 2688) |||
    (0x4580000000000000007f40000000 <<< 2880) |||
    (0x2000000000000000000000000000000000002000 <<< 3264),
    (-2, 5), .west⟩

theorem arrived : Flat.replay checkpoint 327 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-2, 5)] = some toggle := by decide +kernel

def black : List Cell := [
    (-7, 2), (-7, 3), (-6, 3), (-6, 4), (-5, -4),
    (-5, -3), (-5, 0), (-5, 2), (-5, 3), (-5, 5),
    (-4, -5), (-4, -2), (-4, 2), (-4, 3), (-4, 4),
    (-4, 5), (-3, -6), (-3, -5), (-3, -4), (-3, 0),
    (-3, 2), (-3, 4), (-2, -6), (-2, -4), (-2, -1),
    (-2, 2), (-2, 4), (-2, 5), (-1, -2), (-1, -1),
    (-1, 2), (-1, 4), (0, -5), (0, -1), (0, 2),
    (0, 3), (0, 4), (1, -6), (1, -3), (1, -1),
    (1, 4), (1, 9), (1, 11), (2, -6), (2, -3),
    (2, -2), (2, 3), (2, 4), (2, 5), (3, -5),
    (3, -2), (3, 1), (3, 2), (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 72) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after6223 : Walk :=
  ⟨72,
    (0x600000000000000000000000000000000 <<< 1344) |||
    (0xf7ffb30000000000005e00e60000000000003300 <<< 1536) |||
    (0x120d135000000000000a207a4800000000000d49b668000 <<< 1728) |||
    (0x34000000000000945b4400000000000122a80c0000000000 <<< 1920) |||
    (0x8b673400000000000074d66400000000000074c1 <<< 2112) |||
    (0x1efdf5d000000000001145b7f8000000000015d329a8000 <<< 2304) |||
    (0x50000000000000f304100000000000004814a60000000000 <<< 2496) |||
    (0x3f6d034000000000001782641000000000000cc56e <<< 2688) |||
    (0x7ef9fa00000000000378920000000000002820c4480000 <<< 2880) |||
    (0x980000000000020168a4000000000001a6e40e0000000000 <<< 3072) |||
    (0x23804280000000000010fb86800000000000017c72 <<< 3264) |||
    (0xe4bf860000000000010a1ca000000000000206a01000000 <<< 3456) |||
    (0x8800000000000315de680000000000038881300000000000 <<< 3648) |||
    (0x141654000000000000100841000000000000172a4 <<< 3840) |||
    (0x1fe758c000000000000a6f1f20000000000007de33400000 <<< 4032) |||
    (0x2000000000007f74d4700000000000246ff7d00000000000 <<< 4224) |||
    (0x1cfa3f8000000000001fa1104c00000000000949889 <<< 4416) |||
    (0x2c0000000000000000aa66000000000000009e7900000000 <<< 4608) |||
    (0xf00000000000000001680000000000000001 <<< 4800) |||
    (0x600000 <<< 4992),
    (7, 27), .south⟩

theorem chunk6223 :
    Flat.replay narrow 6223 = some after6223 := by decide +kernel

theorem continued : narrow.run 6223 = some after6223 :=
  (Flat.replay_agrees chunk6223)

theorem tail : BlockCert after6223.state 99 (2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 327) (-2, 5) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C327
namespace C261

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
    (0x3d0000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-3, 4), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x20000000000000000000 <<< 88320),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨48,
    (0x9300000000006600000000000000000000000000000 <<< 768) |||
    (0x3c0000000000c900000000016080000000010680000 <<< 960) |||
    (0x4100000000008b00000000008780000000000280000 <<< 1152) |||
    (0x3f00000 <<< 1344) |||
    (0x2000000000000000000000002000000000000000000 <<< 1536),
    (-3, 4), .east⟩

theorem arrived : Flat.replay checkpoint 261 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-3, 4)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-4, -5),
    (-4, -2), (-4, 1), (-4, 2), (-4, 3), (-4, 4),
    (-3, -6), (-3, -5), (-3, -4), (-3, 0), (-3, 1),
    (-3, 2), (-3, 4), (-2, -6), (-2, -4), (-2, -1),
    (-2, 1), (-2, 4), (-1, -2), (-1, -1), (-1, 2),
    (-1, 4), (0, -5), (0, -1), (0, 4), (1, -6),
    (1, -3), (1, -1), (1, 4), (1, 9), (1, 11),
    (2, -6), (2, -3), (2, -2), (2, 3), (3, -5),
    (3, -2), (3, 1), (3, 2), (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 48) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after4583 : Walk :=
  ⟨48,
    (0x3003c00000000001800000000000000000000000000 <<< 192) |||
    (0x606e40000000be2540000000807d200000004e65a00 <<< 384) |||
    (0xe8c73380000049880a40000032e607e0000001b57ce00 <<< 576) |||
    (0x5e45ee00000076c25c0000000ffd7c000000934181000 <<< 768) |||
    (0x5e5a1000000040cd240000002298ae00000035bada000 <<< 960) |||
    (0x90b8290800005cfb7e680000365dbbf000003095ee600 <<< 1152) |||
    (0x65566000000baeaa9000004731a6080000a754fa080 <<< 1344) |||
    (0x1e1dc70000002ddb6f000000253ee6000000145f4e000 <<< 1536) |||
    (0x49ec0000000046bc0000000112bc000000c3778800 <<< 1728) |||
    (0x8d1200000000836700000000833d000000007b0000 <<< 1920) |||
    (0x180000000003240000000007ce000000000b8ac00 <<< 2112),
    (-10, -12), .north⟩

theorem chunk4583 :
    Flat.replay narrow 4583 = some after4583 := by decide +kernel

theorem continued : narrow.run 4583 = some after4583 :=
  (Flat.replay_agrees chunk4583)

theorem tail : BlockCert after4583.state 99 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 261) (-3, 4) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C261
namespace C120

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x5c00000000000000000000000000000000000 <<< 86592) |||
    (0x8f0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x84000 <<< 87552) |||
    (0x4200000000000 <<< 87936) |||
    (0x3c0000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-4, 2), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x1000 <<< 87552),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨34,
    (0x24000000090000000480000000c000000000000000000 <<< 384) |||
    (0x1e0000000840000004280000011e0000002e0000 <<< 576) |||
    (0x4000000000000000000000000000000000 <<< 768) |||
    (0x400 <<< 960),
    (-4, 2), .north⟩

theorem arrived : Flat.replay checkpoint 120 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-4, 2)] = some toggle := by decide +kernel

def black : List Cell := [
    (-4, 1), (-4, 2), (-3, -2), (-3, -1), (-3, 1),
    (-3, 3), (-2, -3), (-2, 0), (-2, 1), (-2, 2),
    (-2, 4), (-1, -4), (-1, 0), (-1, 1), (-1, 4),
    (0, -4), (0, -2), (0, -1), (0, 0), (0, 4),
    (1, -3), (1, 4), (1, 9), (1, 11), (2, 0),
    (2, 3), (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 34) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after2237 : Walk :=
  ⟨34,
    (0x43ea00085ad840070e801001c09008002103fc0007800000 <<< 0) |||
    (0x6101365a744040399ad0130c9c98046064ac011c74480028 <<< 192) |||
    (0xb278530039a45320040cdd040119cd3100e2d786405472f <<< 384) |||
    (0xc214001db482800a48fd20020c41d80048a30e00044b2500 <<< 576) |||
    (0x600000003c4000001680000004b0000000ab9260002f <<< 768) |||
    (0x400 <<< 960),
    (7, 4), .east⟩

theorem chunk2237 :
    Flat.replay narrow 2237 = some after2237 := by decide +kernel

theorem continued : narrow.run 2237 = some after2237 :=
  (Flat.replay_agrees chunk2237)

theorem tail : BlockCert after2237.state 0 (2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 120) (-4, 2) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C120
namespace C175

def contact : Walk :=
  ⟨416,
    (0x600000000000000000000000000000000000 <<< 84096) |||
    (0x230000000000000000000000000000000000000000000 <<< 84480) |||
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
    (0, -5), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x100000000000000000000000000000000000000000000 <<< 84480),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x3300000600000000000000000000000000000000000000 <<< 0) |||
    (0x4200008100008b80005e80001400001100003880002680 <<< 192) |||
    (0x2000000000002000000000000000000000000000003c00 <<< 384),
    (0, -5), .west⟩

theorem arrived : Flat.replay checkpoint 175 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(0, -5)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-4, -5),
    (-4, -2), (-4, 1), (-4, 2), (-3, -6), (-3, -5),
    (-3, -4), (-3, 0), (-3, 1), (-3, 3), (-2, -6),
    (-2, -4), (-2, -1), (-2, 0), (-2, 4), (-1, -3),
    (-1, 0), (-1, 1), (-1, 4), (0, -5), (0, -3),
    (0, -2), (0, -1), (0, 0), (0, 4), (1, -5),
    (1, -4), (1, -3), (1, 4), (1, 9), (1, 11),
    (2, 0), (2, 3), (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after462 : Walk :=
  ⟨24,
    (0x11e900113500099480061680000f0000060000000000000 <<< 0) |||
    (0x514000aa0000d180002640003be000d790010af8012538 <<< 192) |||
    (0x20000000000020000000000000000003000004800039c0 <<< 384),
    (-5, -4), .west⟩

theorem chunk462 :
    Flat.replay narrow 462 = some after462 := by decide +kernel

theorem continued : narrow.run 462 = some after462 :=
  (Flat.replay_agrees chunk462)

theorem tail : BlockCert after462.state 100 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 175) (0, -5) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C175
namespace C153

def contact : Walk :=
  ⟨416,
    (0x18800 <<< 85056) |||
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
    (-3, -4), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x2000 <<< 85056),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x4200008100008b80005e80001400001100002380001a80 <<< 192) |||
    (0x2000000000002000000000000000000000000000003c00 <<< 384),
    (-3, -4), .east⟩

theorem arrived : Flat.replay checkpoint 153 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-3, -4)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-4, -3),
    (-4, -2), (-4, 1), (-4, 2), (-3, -4), (-3, -3),
    (-3, 0), (-3, 1), (-3, 3), (-2, -1), (-2, 0),
    (-2, 4), (-1, -4), (-1, 0), (-1, 1), (-1, 4),
    (0, -4), (0, -2), (0, -1), (0, 0), (0, 4),
    (1, -3), (1, 4), (1, 9), (1, 11), (2, 0),
    (2, 3), (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after348 : Walk :=
  ⟨24,
    (0x9240006480000300000000000000000000000000000000 <<< 0) |||
    (0xf71000f0a000b000000280003c0000c900016080010440 <<< 192) |||
    (0x2000000000002000003000007e6000b790008a3800b4f8 <<< 384),
    (-3, 4), .west⟩

theorem chunk348 :
    Flat.replay narrow 348 = some after348 := by decide +kernel

theorem continued : narrow.run 348 = some after348 :=
  (Flat.replay_agrees chunk348)

theorem tail : BlockCert after348.state 103 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 153) (-3, -4) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C153

end Langton.Cai7.T0
