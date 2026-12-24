import Jobs.M7.T0.Prefix
import FastNarrow

open Langton Langton.Packed Langton.Shared
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace Langton.Cai7.T0

namespace C42

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0xc00000000000 <<< 85440) |||
    (0x3a0000000000000000000 <<< 85824) |||
    (0x22000000000000000000000000000 <<< 86208) |||
    (0x2400000000000000000000000000000000000 <<< 86592) |||
    (0x1c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (1, -3), .south⟩

def toggle : Walk :=
  ⟨416,
    (0x2000000000000 <<< 85440),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨60,
    (0xe80000000000000b0000000000000060000000000000 <<< 1536) |||
    (0x70000000000000090000000000000088000000000 <<< 1728) |||
    (0x80000000000000000000000000000080000000000000000 <<< 2304),
    (1, -3), .south⟩

theorem arrived : Flat.replay checkpoint 42 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(1, -3)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -3), (-2, 0), (-2, 1),
    (-1, -4), (-1, -3), (-1, -2), (-1, 1), (0, -4),
    (0, -2), (0, 1), (1, -3), (1, -2), (1, -1),
    (1, 0), (1, 9), (1, 11)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 60) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after8000 : Walk :=
  ⟨60,
    (0x30300000000000000000000000000000000000000 <<< 768) |||
    (0xa7c400000000000e0340000000000048180000 <<< 960) |||
    (0xdc0000030080e61dc000000007fd26680000000000310080 <<< 1152) |||
    (0xa1c4000000b0f85e2d2000000e04723e3080000048041fbf <<< 1344) |||
    (0xc93f455680000170f084a4300000382a81faf6000000039a <<< 1536) |||
    (0x5a53a0f1fc00000767d00f9250000022f321a1448000011 <<< 1728) |||
    (0x47273f38b9000002c1d802e238000006c42ed8ee8000 <<< 1920) |||
    (0x6a00000336e84a42200000218ff516ee00000413aeb4cba0 <<< 2112) |||
    (0x334800000003f43b6b04000000779b7260a000002268adfa <<< 2304) |||
    (0x5935c240000000046be50e000000005af95fa00000001dd <<< 2496) |||
    (0x165c3640000000012887dc000000000835a52180000000 <<< 2688) |||
    (0x84f300000000007438c8000000000d02804000000 <<< 2880) |||
    (0xc000000000000072000000 <<< 3072),
    (-7, -9), .south⟩

theorem chunk8000 :
    Flat.replay narrow 8000 = some after8000 := by decide +kernel

def after10420 : Walk :=
  ⟨60,
    (0x33ed00000000000001e00000000000000c0000000 <<< 768) |||
    (0x15fa4a0120000003c87cee0a00000001801d2290000 <<< 960) |||
    (0x5c000038acda38172000013cf9182e7f00000cafb5e70c70 <<< 1152) |||
    (0x4c24000000f29ae42b200000005dfadc76800002e721df87 <<< 1344) |||
    (0xae73fb5680000f78d9860430000060558f3ef6000007fa22 <<< 1536) |||
    (0x27a4c48cafc00002298712dc250000269c7b73744800012f <<< 1728) |||
    (0x70f727b0b90000172997ff6238000292e0c7f4ee8000 <<< 1920) |||
    (0x6a000013cee83d82200001164ff7faee00000c74aef9cba0 <<< 2112) |||
    (0x334800000093f43b6b04000013f79b4260a000012a68a842 <<< 2304) |||
    (0x5935c240000000046be50e000000005ae15fa00000601dd <<< 2496) |||
    (0x165c3640000000012887dc000000000835a52180000000 <<< 2688) |||
    (0x84f300000000007438c8000000000d02804000000 <<< 2880) |||
    (0xc000000000000072000000 <<< 3072),
    (21, -9), .south⟩

theorem chunk10420 :
    Flat.replay after8000 2420 = some after10420 := by decide +kernel

theorem continued : narrow.run 10420 = some after10420 :=
  (joinAt 10420
      (Flat.replay_agrees chunk8000)
      (Flat.replay_agrees chunk10420) rfl)

theorem tail : BlockCert after10420.state 0 (2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 42) (1, -3) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C42
namespace C318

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
    (0x19800000000000000000000000000 <<< 88704) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (1, 5), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x20000000000000000000000000000 <<< 88704),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨40,
    (0xc90000000160800000010680000000930000000066 <<< 576) |||
    (0x51e00000009fa0000000800000000002800000003c00 <<< 768) |||
    (0x3980000000074000 <<< 960) |||
    (0x2000000000000000000020000000 <<< 1152),
    (1, 5), .north⟩

theorem arrived : Flat.replay checkpoint 318 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(1, 5)] = some toggle := by decide +kernel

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
    (2, 3), (3, -5), (3, -2), (3, 1), (3, 2),
    (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 40) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after2762 : Walk :=
  ⟨40,
    (0x13680000000cf00000000060000000000000000000000 <<< 0) |||
    (0x215c00000010938000000e91000000028500000003948000 <<< 192) |||
    (0x8000000b3e19800007082a400000cbc0e0000019bfa00000 <<< 384) |||
    (0x1b6bda00000d56fe0000020cce000013595400001d1c <<< 576) |||
    (0x9f73a4000022f208000031d3800000300b70000119819 <<< 768) |||
    (0x54ce2800001896d80000a2d4c400014bbd2e00011ca07e0 <<< 960) |||
    (0x30000000006200600000b4fc900000930938000 <<< 1152),
    (-10, -12), .south⟩

theorem chunk2762 :
    Flat.replay narrow 2762 = some after2762 := by decide +kernel

theorem continued : narrow.run 2762 = some after2762 :=
  (Flat.replay_agrees chunk2762)

theorem tail : BlockCert after2762.state 103 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 318) (1, 5) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C318
namespace C20

def contact : Walk :=
  ⟨416,
    (0x28000000000000000000000000000 <<< 86208) |||
    (0x2400000000000000000000000000000000000 <<< 86592) |||
    (0x1c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-2, -2), .south⟩

def toggle : Walk :=
  ⟨416,
    (0x40000000000000000000 <<< 85824),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨28,
    (0xa0000001000000000000000000000000000000000000000 <<< 192) |||
    (0x7000000900000 <<< 384) |||
    (0x80000000000000800000000000000000000 <<< 576),
    (-2, -2), .south⟩

theorem arrived : Flat.replay checkpoint 20 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-2, -2)] = some toggle := by decide +kernel

def black : List Cell := [
    (-2, -2), (-2, 0), (-2, 1), (-1, -1), (-1, 1),
    (0, 1), (1, -1), (1, 0), (1, 9), (1, 11)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 28) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after936 : Walk :=
  ⟨28,
    (0x120a0000d7180001c6800009f00000660000000000000000 <<< 0) |||
    (0x45c800074dc00011b40009a600001a08002fdb800387a000 <<< 192) |||
    (0x400089040005d1c0004a9400050a00004aa000041a0000 <<< 384) |||
    (0x800000000000008000003f3000040c80008 <<< 576),
    (-4, -10), .south⟩

theorem chunk936 :
    Flat.replay narrow 936 = some after936 := by decide +kernel

theorem continued : narrow.run 936 = some after936 :=
  (Flat.replay_agrees chunk936)

theorem tail : BlockCert after936.state 0 (2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 20) (-2, -2) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C20
namespace C148

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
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
    (-4, -4), .south⟩

def toggle : Walk :=
  ⟨416,
    (0x1000 <<< 85056),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x4200008100008b80005e80001400001100002200001900 <<< 192) |||
    (0x2000000000002000000000000000000000000000003c00 <<< 384),
    (-4, -4), .south⟩

theorem arrived : Flat.replay checkpoint 148 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-4, -4)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, 0), (-5, 1), (-4, -4), (-4, -2), (-4, 1),
    (-4, 2), (-3, -3), (-3, 0), (-3, 1), (-3, 3),
    (-2, -1), (-2, 0), (-2, 4), (-1, -4), (-1, 0),
    (-1, 1), (-1, 4), (0, -4), (0, -2), (0, -1),
    (0, 0), (0, 4), (1, -3), (1, 4), (1, 9),
    (1, 11), (2, 0), (2, 3), (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after449 : Walk :=
  ⟨24,
    (0x10620010c20009840006780000000000000000000000000 <<< 0) |||
    (0xf71000f0a000b000000280003d8000c840016020010720 <<< 192) |||
    (0x2000000000002000003000007e6000b790008a3800b4f8 <<< 384),
    (-3, 4), .west⟩

theorem chunk449 :
    Flat.replay narrow 449 = some after449 := by decide +kernel

theorem continued : narrow.run 449 = some after449 :=
  (Flat.replay_agrees chunk449)

theorem tail : BlockCert after449.state 103 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 148) (-4, -4) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C148
namespace C21

def contact : Walk :=
  ⟨416,
    (0x40000000000000000000 <<< 85824) |||
    (0x28000000000000000000000000000 <<< 86208) |||
    (0x2400000000000000000000000000000000000 <<< 86592) |||
    (0x1c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-3, -2), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x20000000000000000000 <<< 85824),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x1c00002400002800000600000000000000 <<< 192) |||
    (0x2000000000002000000000000000000000000000000000 <<< 384),
    (-3, -2), .west⟩

theorem arrived : Flat.replay checkpoint 21 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-3, -2)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-2, -2), (-2, 0), (-2, 1), (-1, -1),
    (-1, 1), (0, 1), (1, -1), (1, 0), (1, 9),
    (1, 11)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after333 : Walk :=
  ⟨24,
    (0xe2a0004e900032d00001e00000c0000000000000000000 <<< 0) |||
    (0x480002040000c400021c00045200049f000347000b920 <<< 192) |||
    (0x2000000000002000000000000000000000000000000300 <<< 384),
    (-3, -5), .south⟩

theorem chunk333 :
    Flat.replay narrow 333 = some after333 := by decide +kernel

theorem continued : narrow.run 333 = some after333 :=
  (Flat.replay_agrees chunk333)

theorem tail : BlockCert after333.state 0 (2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 21) (-3, -2) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C21

end Langton.Cai7.T0
