import Jobs.M7.T0.Prefix
import FastNarrow

open Langton Langton.Packed Langton.Shared
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace Langton.Cai7.T0

namespace C105

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x5c00000000000000000000000000000000000 <<< 86592) |||
    (0x8c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x88000 <<< 87552) |||
    (0x4400000000000 <<< 87936) |||
    (0x340000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-1, 4), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x80000000000000000000 <<< 88320),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨54,
    (0x12000000000000300000000000000000000000000000 <<< 1152) |||
    (0xb80000000000009000000000000240000000 <<< 1344) |||
    (0x780000000000022000000000001100000000000046 <<< 1536) |||
    (0x10000000000000000000000000010000000000000 <<< 1920),
    (-1, 4), .east⟩

theorem arrived : Flat.replay checkpoint 105 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-1, 4)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -3), (-2, 0), (-2, 1),
    (-2, 3), (-2, 4), (-1, -4), (-1, 0), (-1, 1),
    (-1, 2), (-1, 4), (0, -4), (0, -2), (0, -1),
    (0, 0), (0, 4), (1, -3), (1, 4), (1, 9),
    (1, 11), (2, 0), (2, 3), (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 54) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after5844 : Walk :=
  ⟨54,
    (0x93f48000000001805a000000000000f000000000000180 <<< 0) |||
    (0x800000000271ce000000001ff89000000000710d40000000 <<< 192) |||
    (0x1c46c59000000024841fe0000000648a8a400000000c799f <<< 384) |||
    (0x700009301a5ff5400018000640c800000005f24758000000 <<< 576) |||
    (0xf5b9cee20000145d471dc80001711347320800071a0016af <<< 768) |||
    (0x5000004c062b424000008c1ad3f1000001252dab79c00005 <<< 960) |||
    (0x301a404788000180377833e0000b7072546a8000220673a4 <<< 1152) |||
    (0x7810000008124b7d4000001241880900000015d501a20000 <<< 1344) |||
    (0x2aa2d000000000293ff54000000585c12080000028539 <<< 1536) |||
    (0xa1700000000c12ea400000005a0788800000012c9d940000 <<< 1728) |||
    (0x12e880000000019afc000000000ffda0000000185 <<< 1920) |||
    (0x33000000000001f200000000000b1c000000000069f00 <<< 2112),
    (-7, 10), .east⟩

theorem chunk5844 :
    Flat.replay narrow 5844 = some after5844 := by decide +kernel

theorem continued : narrow.run 5844 = some after5844 :=
  (Flat.replay_agrees chunk5844)

theorem tail : BlockCert after5844.state 99 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 105) (-1, 4) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C105
namespace C385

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
    (0x710800000000000000000 <<< 88320) |||
    (0x46380000000000000000000000000 <<< 88704) |||
    (0xf90000000000000000000000000000000000 <<< 89088) |||
    (0x66000000000000000000000000000000000000000000 <<< 89472) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-7, 4), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x2000000000000000000 <<< 88320),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨60,
    (0x24c000000000000198000000000000000000000000000000 <<< 1344) |||
    (0x32400000000000058200000000000041a000000000000 <<< 1536) |||
    (0x20000000000000000a0000000000000f0000000000 <<< 1728) |||
    (0x1c4a0000000000014780000000000027e800000 <<< 1920) |||
    (0x1980000000000003e400000000000118e00 <<< 2112) |||
    (0x80000000000000000000000000000080000000000000000 <<< 2304),
    (-7, 4), .east⟩

theorem arrived : Flat.replay checkpoint 385 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-7, 4)] = some toggle := by decide +kernel

def black : List Cell := [
    (-9, 4), (-9, 5), (-8, 5), (-8, 6), (-7, 2),
    (-7, 3), (-7, 4), (-7, 5), (-7, 7), (-6, 3),
    (-6, 7), (-5, -4), (-5, -3), (-5, 0), (-5, 2),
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
  Narrow.sameState (w := 416) (v := 60) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after5349 : Walk :=
  ⟨60,
    (0x4e00000000003fc300000000000000000000000000000000 <<< 1152) |||
    (0x4afdb8000000010225428000000009b01270000000006102 <<< 1344) |||
    (0x1b0882ec00000001fe80cdc000000014116588000000011 <<< 1536) |||
    (0x13b5314e0000000108f234a000000011179600000000 <<< 1728) |||
    (0x46e479da00000002510895e000000010f114fa000 <<< 1920) |||
    (0xbd20000000455faad0000000047b5d5d200000004fb50762 <<< 2112) |||
    (0x5b6e60200000040de41dfa000000454f53504000000477b7 <<< 2304) |||
    (0x2a589000000000051bdb1e1800000043ad497e400000047 <<< 2496) |||
    (0x268d080000000001afb24000000000051bb400000000 <<< 2688) |||
    (0x1f9fea0000000000941fc00000000007f00d000000 <<< 2880) |||
    (0xac6b800000000009fc840000000001c84a2000 <<< 3072) |||
    (0xf000000000000016998000000000012e700 <<< 3264) |||
    (0x60 <<< 3456),
    (9, 21), .south⟩

theorem chunk5349 :
    Flat.replay narrow 5349 = some after5349 := by decide +kernel

theorem continued : narrow.run 5349 = some after5349 :=
  (Flat.replay_agrees chunk5349)

theorem tail : BlockCert after5349.state 99 (2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 385) (-7, 4) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C385
namespace C370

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
    (0xfc0000000000000000000000000000000000 <<< 89088) |||
    (0x66000000000000000000000000000000000000000000 <<< 89472) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-7, 5), .south⟩

def toggle : Walk :=
  ⟨416,
    (0x200000000000000000000000000 <<< 88704),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨52,
    (0x24c00000000001980000000000000000000000000 <<< 960) |||
    (0xf000000000003240000000000582000000000041a000 <<< 1152) |||
    (0x47800000000027e8000000000200000000000000a0000000 <<< 1344) |||
    (0x3f000000000011980000000001c400000000001 <<< 1536) |||
    (0x800000000000000000000000001980 <<< 1728) |||
    (0x80000000 <<< 1920),
    (-7, 5), .south⟩

theorem arrived : Flat.replay checkpoint 370 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-7, 5)] = some toggle := by decide +kernel

def black : List Cell := [
    (-7, 2), (-7, 3), (-7, 5), (-7, 7), (-6, 3),
    (-6, 5), (-6, 6), (-6, 7), (-5, -4), (-5, -3),
    (-5, 0), (-5, 2), (-5, 3), (-5, 6), (-4, -5),
    (-4, -2), (-4, 2), (-4, 3), (-4, 4), (-4, 6),
    (-3, -6), (-3, -5), (-3, -4), (-3, 0), (-3, 2),
    (-3, 5), (-3, 6), (-3, 7), (-2, -6), (-2, -4),
    (-2, -1), (-2, 2), (-2, 5), (-2, 6), (-2, 7),
    (-1, -2), (-1, -1), (-1, 2), (-1, 6), (0, -5),
    (0, -1), (0, 2), (0, 3), (0, 4), (1, -6),
    (1, -3), (1, -1), (1, 4), (1, 9), (1, 11),
    (2, -6), (2, -3), (2, -2), (2, 3), (2, 4),
    (2, 5), (3, -5), (3, -2), (3, 1), (3, 2),
    (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 52) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after1807 : Walk :=
  ⟨52,
    (0xe00000000000300000000000000000000000000000000000 <<< 768) |||
    (0x14fb8000000001c428000000000921000000000064 <<< 960) |||
    (0x9bb74000000002c4d80000000029070000000003d2000 <<< 1152) |||
    (0x5654000000011d5700000000115818000000011fc8400000 <<< 1344) |||
    (0x1d72900000000127a50000000010cd6c000000010 <<< 1536) |||
    (0x12690a00000000879d00000000000e2c000000015878c <<< 1728) |||
    (0xb6b0000000006f0d4000000009f71c000000013304e0000 <<< 1920) |||
    (0xf8000000007ded000000000b4be0000000008ad000000000 <<< 2112) |||
    (0x58e0000000000d3e000000000174400000000335 <<< 2304) |||
    (0x19800000000003e400 <<< 2496),
    (-11, 18), .east⟩

theorem chunk1807 :
    Flat.replay narrow 1807 = some after1807 := by decide +kernel

theorem continued : narrow.run 1807 = some after1807 :=
  (Flat.replay_agrees chunk1807)

theorem tail : BlockCert after1807.state 99 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 370) (-7, 5) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C370
namespace C133

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x5c80000000000000000000000000000000000 <<< 86592) |||
    (0x8b8000000000000000000000000000000000000000000 <<< 86976) |||
    (0x81000 <<< 87552) |||
    (0x4200000000000 <<< 87936) |||
    (0x3c0000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-3, 0), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x200000000000000000000000000000000000 <<< 86592),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x4200008100008b80005e80001200001200002400001800 <<< 192) |||
    (0x2000000000002000000000000000000000000000003c00 <<< 384),
    (-3, 0), .east⟩

theorem arrived : Flat.replay checkpoint 133 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-3, 0)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, 0), (-5, 1), (-4, 1), (-4, 2), (-3, -2),
    (-3, -1), (-3, 0), (-3, 1), (-3, 3), (-2, -3),
    (-2, 0), (-2, 4), (-1, -4), (-1, 0), (-1, 1),
    (-1, 4), (0, -4), (0, -2), (0, -1), (0, 0),
    (0, 4), (1, -3), (1, 4), (1, 9), (1, 11),
    (2, 0), (2, 3), (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after467 : Walk :=
  ⟨24,
    (0x1714501c6ce009f9c0066600000000000000000000000000 <<< 0) |||
    (0x421800812400e80e0046fa014cc0003c28056d2000fd70 <<< 192) |||
    (0x2000000000002000000000000000000000000000003c00 <<< 384),
    (2, -6), .south⟩

theorem chunk467 :
    Flat.replay narrow 467 = some after467 := by decide +kernel

theorem continued : narrow.run 467 = some after467 :=
  (Flat.replay_agrees chunk467)

theorem tail : BlockCert after467.state 0 (2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 133) (-3, 0) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C133
namespace C86

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x4400000000000000000000000000000000000 <<< 86592) |||
    (0x8c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0xb8000 <<< 87552) |||
    (0x6000000000000 <<< 87936) |||
    (0x300000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-1, 3), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x800000000000 <<< 87936),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x680000b800008c00004400001200001200002400001800 <<< 192) |||
    (0x2000000000002000000000000000000000000000003000 <<< 384),
    (-1, 3), .north⟩

theorem arrived : Flat.replay checkpoint 86 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-1, 3)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -3), (-2, 0), (-2, 1),
    (-1, -4), (-1, 1), (-1, 2), (-1, 3), (0, -4),
    (0, -2), (0, -1), (0, 2), (0, 4), (1, -3),
    (1, 2), (1, 3), (1, 4), (1, 9), (1, 11),
    (2, 0), (2, 3), (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after355 : Walk :=
  ⟨24,
    (0x9300006600000000000000000000000000000000000000 <<< 0) |||
    (0xff1000f0a000b000000280003c0000c900017880010680 <<< 192) |||
    (0x200000000000200000300000666000b790008a3800b4f8 <<< 384),
    (-3, 4), .west⟩

theorem chunk355 :
    Flat.replay narrow 355 = some after355 := by decide +kernel

theorem continued : narrow.run 355 = some after355 :=
  (Flat.replay_agrees chunk355)

theorem tail : BlockCert after355.state 103 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 86) (-1, 3) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C86

end Langton.Cai7.T0
