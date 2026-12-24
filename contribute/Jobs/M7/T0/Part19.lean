import Jobs.M7.T0.Prefix
import FastNarrow

open Langton Langton.Packed Langton.Shared
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace Langton.Cai7.T0

namespace C128

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x5c00000000000000000000000000000000000 <<< 86592) |||
    (0x8a0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x81000 <<< 87552) |||
    (0x4200000000000 <<< 87936) |||
    (0x3c0000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-4, 0), .south⟩

def toggle : Walk :=
  ⟨416,
    (0x100000000000000000000000000000000000 <<< 86592),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨60,
    (0x48000000000000090000000000000060000000000000 <<< 1536) |||
    (0x228000000000000174000000000000048000000000 <<< 1728) |||
    (0xf0000000000000108000000000000204000000 <<< 1920) |||
    (0x80000000000000000000000000000080000000000000000 <<< 2304),
    (-4, 0), .south⟩

theorem arrived : Flat.replay checkpoint 128 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-4, 0)] = some toggle := by decide +kernel

def black : List Cell := [
    (-4, 0), (-4, 2), (-3, -2), (-3, -1), (-3, 1),
    (-3, 3), (-2, -3), (-2, 0), (-2, 4), (-1, -4),
    (-1, 0), (-1, 1), (-1, 4), (0, -4), (0, -2),
    (0, -1), (0, 0), (0, 4), (1, -3), (1, 4),
    (1, 9), (1, 11), (2, 0), (2, 3), (3, 1),
    (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 60) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after6465 : Walk :=
  ⟨60,
    (0x4800000000000003000000000000000000000 <<< 960) |||
    (0x9b2400000000a62af34000000007fa5f980000000000e433 <<< 1152) |||
    (0x3aebc2000000001d5b94c00000000111239880000000128a <<< 1344) |||
    (0x1f2e551c00000000da1ad940000000018e742000000001 <<< 1536) |||
    (0x47520000000000044f1300000000168ae24800000 <<< 1728) |||
    (0x1b270a0000000000a1bcd80000000005fe888000 <<< 1920) |||
    (0xbcf800000000ff21740000000005592bc000000001428fd4 <<< 2112) |||
    (0x9719722000000004725c1a0000000076430ec00000000bf7 <<< 2304) |||
    (0x5fbbc55a000000029b421bc0000000bb6bde580000000 <<< 2496) |||
    (0xf1c498f40000000093d451400000004b59ed120000 <<< 2688) |||
    (0x6c00000005044ee140000000159f0afe0000000a730a0ee0 <<< 2880) |||
    (0xba530000000061acfbe80000000b64c67bc000000094edb0 <<< 3072) |||
    (0x1843800000000003042000000000005a27000000000304 <<< 3264) |||
    (0x1e000000000000021000000000 <<< 3456),
    (-23, 18), .west⟩

theorem chunk6465 :
    Flat.replay narrow 6465 = some after6465 := by decide +kernel

theorem continued : narrow.run 6465 = some after6465 :=
  (Flat.replay_agrees chunk6465)

theorem tail : BlockCert after6465.state 0 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 128) (-4, 0) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C128
namespace C6

def contact : Walk :=
  ⟨416,
    (0x30000000000000000000000000000 <<< 86208) |||
    (0x2800000000000000000000000000000000000 <<< 86592) |||
    (0x40000000000000000000000000000000000000000000 <<< 86976) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-1, 1), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x80000000000000000000000000000000000000000000 <<< 86976),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨30,
    (0x6000000500000018000000000000 <<< 384) |||
    (0x10000000000000000000000000000000000000000 <<< 576) |||
    (0x10000000 <<< 768),
    (-1, 1), .north⟩

theorem arrived : Flat.replay checkpoint 6 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-1, 1)] = some toggle := by decide +kernel

def black : List Cell := [
    (-2, 1), (-1, 0), (-1, 1), (0, -1), (1, -1),
    (1, 0), (1, 9), (1, 11)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 30) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after3339 : Walk :=
  ⟨30,
    (0xf68007ca50001c5850002785200066768000000c00000060 <<< 0) |||
    (0x74b1f00395e5200186d64000025100025f6400183f500083 <<< 192) |||
    (0x901a4ffe40182a5d029c0e880e52078013dc9c0018704000 <<< 384) |||
    (0x8c7200e24104050f3d101088e1402664ff0025626c05c5b4 <<< 576) |||
    (0x30000007200000e503001c <<< 768),
    (-1, -10), .east⟩

theorem chunk3339 :
    Flat.replay narrow 3339 = some after3339 := by decide +kernel

theorem continued : narrow.run 3339 = some after3339 :=
  (Flat.replay_agrees chunk3339)

theorem tail : BlockCert after3339.state 103 (2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 6) (-1, 1) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C6
namespace C329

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
    (0x400000000000000000000000000000000000 <<< 89088) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-1, 6), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x800000000000000000000000000000000000 <<< 89088),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨46,
    (0xb040000000020d000000000498000000000cc00000000 <<< 768) |||
    (0x400000000000050000000001e000000000192000000 <<< 960) |||
    (0x22c000000000fe80000000028f0000000013f4000 <<< 1152) |||
    (0x100000000000000000000000000000000001800 <<< 1344) |||
    (0x10000000000000 <<< 1536),
    (-1, 6), .east⟩

theorem arrived : Flat.replay checkpoint 329 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-1, 6)] = some toggle := by decide +kernel

def black : List Cell := [
    (-7, 2), (-7, 3), (-6, 3), (-6, 4), (-5, -4),
    (-5, -3), (-5, 0), (-5, 2), (-5, 3), (-5, 5),
    (-4, -5), (-4, -2), (-4, 2), (-4, 3), (-4, 4),
    (-4, 5), (-3, -6), (-3, -5), (-3, -4), (-3, 0),
    (-3, 2), (-3, 4), (-2, -6), (-2, -4), (-2, -1),
    (-2, 2), (-2, 4), (-2, 5), (-2, 6), (-1, -2),
    (-1, -1), (-1, 2), (-1, 4), (-1, 6), (0, -5),
    (0, -1), (0, 2), (0, 3), (0, 4), (1, -6),
    (1, -3), (1, -1), (1, 4), (1, 9), (1, 11),
    (2, -6), (2, -3), (2, -2), (2, 3), (2, 4),
    (2, 5), (3, -5), (3, -2), (3, 1), (3, 2),
    (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 46) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after2544 : Walk :=
  ⟨46,
    (0x20000000003f000000000000000000000000000000000000 <<< 384) |||
    (0x9ba8000000020a8000000004a1000000000ec40000000016 <<< 576) |||
    (0xb04c000000027c900000000d30800000002d9600000000 <<< 768) |||
    (0x26034580000122a6dc000001603980000015c40c0000 <<< 960) |||
    (0x7000001468ee8000002d87e2000000ee74440000045440d0 <<< 1152) |||
    (0xee200000216388400000c2ad2100000382f69c0000082042 <<< 1344) |||
    (0xc4460000007c97e70000009a5208000001da06e000000418 <<< 1536) |||
    (0x16e6000000004a9400000000a0e8000000024b700000001c <<< 1728) |||
    (0x600000000003c000000000 <<< 1920),
    (3, 14), .east⟩

theorem chunk2544 :
    Flat.replay narrow 2544 = some after2544 := by decide +kernel

theorem continued : narrow.run 2544 = some after2544 :=
  (Flat.replay_agrees chunk2544)

theorem tail : BlockCert after2544.state 100 (2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 329) (-1, 6) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C329
namespace C441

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
    (0x50f800000000000000000 <<< 88320) |||
    (0x5e380000000000000000000000000 <<< 88704) |||
    (0xf90000000000000000000000000000000000 <<< 89088) |||
    (0x66000000000000000000000000000000000000000000 <<< 89472) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (3, 4), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x800000000000000000000 <<< 88320),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨30,
    (0xb04000020d0000049800000cc0000000000000000000000 <<< 192) |||
    (0x1b880001e1400005800000005000001e000001920000 <<< 384) |||
    (0x100000000000000033000001f200002f1c0001a1f <<< 576) |||
    (0x10000000 <<< 768),
    (3, 4), .east⟩

theorem arrived : Flat.replay checkpoint 441 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(3, 4)] = some toggle := by decide +kernel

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
    (3, 2), (3, 4), (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 30) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after842 : Walk :=
  ⟨30,
    (0x800000000000000000000000000000000000000000000000 <<< 0) |||
    (0xc6060002850000045400000c48000001200000090000001 <<< 192) |||
    (0x849638021a0240048895000d4792000beb68002f10c00 <<< 384) |||
    (0x605a0030420401f3c0c80bb2c51024be0140904b42023efb <<< 576) |||
    (0x10000000 <<< 768),
    (-10, 3), .west⟩

theorem chunk842 :
    Flat.replay narrow 842 = some after842 := by decide +kernel

theorem continued : narrow.run 842 = some after842 :=
  (Flat.replay_agrees chunk842)

theorem tail : BlockCert after842.state 0 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 441) (3, 4) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C441
namespace C36

def contact : Walk :=
  ⟨416,
    (0x1400000000000 <<< 85440) |||
    (0xa0000000000000000000 <<< 85824) |||
    (0x22000000000000000000000000000 <<< 86208) |||
    (0x2400000000000000000000000000000000000 <<< 86592) |||
    (0x1c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (0, -4), .south⟩

def toggle : Walk :=
  ⟨416,
    (0x10000 <<< 85056),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x1c00002400002200000a00001400001000 <<< 192) |||
    (0x2000000000002000000000000000000000000000000000 <<< 384),
    (0, -4), .south⟩

theorem arrived : Flat.replay checkpoint 36 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(0, -4)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -3), (-2, 0), (-2, 1),
    (-1, -2), (-1, 1), (0, -4), (0, -3), (0, 1),
    (1, -1), (1, 0), (1, 9), (1, 11)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after409 : Walk :=
  ⟨24,
    (0x3900000600000000000000000000000000000000000000 <<< 0) |||
    (0xf71000f0a000b000006280003c0000bd0000f480005c80 <<< 192) |||
    (0x2000000000002000003000007e6000b790008a3800b4f8 <<< 384),
    (-3, 4), .west⟩

theorem chunk409 :
    Flat.replay narrow 409 = some after409 := by decide +kernel

theorem continued : narrow.run 409 = some after409 :=
  (Flat.replay_agrees chunk409)

theorem tail : BlockCert after409.state 103 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 36) (0, -4) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C36
namespace C163

def contact : Walk :=
  ⟨416,
    (0x10000000000000000000000000000000000000000000 <<< 84480) |||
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
    (-2, -5), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x40000000000000000000000000000000000000000000 <<< 84480),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x500000000000000000000000000000000000000000000 <<< 0) |||
    (0x4200008100008b80005e80001400001100002080001a80 <<< 192) |||
    (0x2000000000002000000000000000000000000000003c00 <<< 384),
    (-2, -5), .east⟩

theorem arrived : Flat.replay checkpoint 163 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-2, -5)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-4, -5),
    (-4, -2), (-4, 1), (-4, 2), (-3, -4), (-3, 0),
    (-3, 1), (-3, 3), (-2, -5), (-2, -1), (-2, 0),
    (-2, 4), (-1, -4), (-1, 0), (-1, 1), (-1, 4),
    (0, -4), (0, -2), (0, -1), (0, 0), (0, 4),
    (1, -3), (1, 4), (1, 9), (1, 11), (2, 0),
    (2, 3), (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after314 : Walk :=
  ⟨24,
    (0x9100006000000000000000000000000000000000000000 <<< 0) |||
    (0xf71000f0a000b000000280003c0000c900016080010680 <<< 192) |||
    (0x2000000000002000003000007e6000b790008a3800b4f8 <<< 384),
    (-3, 4), .west⟩

theorem chunk314 :
    Flat.replay narrow 314 = some after314 := by decide +kernel

theorem continued : narrow.run 314 = some after314 :=
  (Flat.replay_agrees chunk314)

theorem tail : BlockCert after314.state 103 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 163) (-2, -5) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C163

end Langton.Cai7.T0
