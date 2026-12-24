import Jobs.M7.T0.Prefix
import FastNarrow

open Langton Langton.Packed Langton.Shared
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace Langton.Cai7.T0

namespace C199

def contact : Walk :=
  ⟨416,
    (0x6600000000000000000000000000000000000 <<< 84096) |||
    (0x930000000000000000000000000000000000000000000 <<< 84480) |||
    (0x46800 <<< 85056) |||
    (0x8880000000000 <<< 85440) |||
    (0x110000000000000000000 <<< 85824) |||
    (0x14000000000000000000000000000 <<< 86208) |||
    (0x5e80000000000000000000000000000000000 <<< 86592) |||
    (0x8b8000000000000000000000000000000000000000000 <<< 86976) |||
    (0x81000 <<< 87552) |||
    (0x4200000000000 <<< 87936) |||
    (0x3c0000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (4, -3), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x10000000000000 <<< 85440),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨58,
    (0x100000000000023400000000000126000000000000330000 <<< 1344) |||
    (0x2f4000000000000280000000000000880000000000031 <<< 1536) |||
    (0x8400000000000040800000000000117000000000 <<< 1728) |||
    (0x1e00000 <<< 1920) |||
    (0x4000000000000000000000000000000 <<< 2112) |||
    (0x400000000000 <<< 2304),
    (4, -3), .east⟩

theorem arrived : Flat.replay checkpoint 199 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(4, -3)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-4, -5),
    (-4, -2), (-4, 1), (-4, 2), (-3, -6), (-3, -5),
    (-3, -4), (-3, 0), (-3, 1), (-3, 3), (-2, -6),
    (-2, -4), (-2, -1), (-2, 0), (-2, 4), (-1, -3),
    (-1, 0), (-1, 1), (-1, 4), (0, -5), (0, -2),
    (0, -1), (0, 0), (0, 4), (1, -6), (1, 4),
    (1, 9), (1, 11), (2, -6), (2, -4), (2, 0),
    (2, 3), (3, -5), (3, -3), (3, 1), (3, 2),
    (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 58) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after5966 : Walk :=
  ⟨58,
    (0x7f80000000000000000000000000000000000000 <<< 576) |||
    (0xabe00000000e220b00000000012402000000000032010000 <<< 768) |||
    (0x11b4682000000000472308000000007d364400000002f91 <<< 960) |||
    (0x3a69a0280000000ff4a6d400000001659ed10000000 <<< 1152) |||
    (0xd91800000094008fbe00000014bf0afc80000004400bf100 <<< 1344) |||
    (0x213120f0000000c9978bec0000007a35e6c50000002d517 <<< 1536) |||
    (0x191af2400000001464e4100000000a107414000000 <<< 1728) |||
    (0x3800000001a60a2000000000449682000000003dd4e0a00 <<< 1920) |||
    (0x7e72d93800000039ef621a0000000e199063000000010dd5 <<< 2112) |||
    (0x2c84903700000008bd9d32400000018955f700000000 <<< 2304) |||
    (0x410f88000000001c592afc00000006b2f540800 <<< 2496) |||
    (0x328b800000000021f5a0000000000fad40000000000256a4 <<< 2688) |||
    (0x20a80000000000082bb000000000012b040000000000 <<< 2880) |||
    (0x7c2480000000002e04700000000008c9f400000 <<< 3072) |||
    (0x1e000000000000c84c0 <<< 3264),
    (13, -8), .east⟩

theorem chunk5966 :
    Flat.replay narrow 5966 = some after5966 := by decide +kernel

theorem continued : narrow.run 5966 = some after5966 :=
  (Flat.replay_agrees chunk5966)

theorem tail : BlockCert after5966.state 102 (2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 199) (4, -3) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C199
namespace C453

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
    (0xfe380000000000000000000000000 <<< 88704) |||
    (0x8f90000000000000000000000000000000000 <<< 89088) |||
    (0x66000000000000000000000000000000000000000000 <<< 89472) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (1, 6), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x2000000000000000000000000000000000000 <<< 89088),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨48,
    (0x9300000000006600000000000000000000000000000 <<< 768) |||
    (0x3c0000000000c900000000016080000000010680000 <<< 960) |||
    (0xf71000000000f0a000000000b000000000000280000 <<< 1152) |||
    (0x66000000000af9000000000fe3800000000b0f8000 <<< 1344) |||
    (0x2000000000000000000000002000000000000000000 <<< 1536),
    (1, 6), .west⟩

theorem arrived : Flat.replay checkpoint 453 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(1, 6)] = some toggle := by decide +kernel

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
    (1, 5), (1, 6), (1, 9), (1, 11), (2, -6),
    (2, -3), (2, -2), (2, 2), (2, 3), (2, 5),
    (3, -5), (3, -2), (3, 1), (3, 2), (3, 3),
    (3, 4), (3, 5), (3, 6), (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 48) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after5326 : Walk :=
  ⟨48,
    (0xc993ff86700006660004e00000000003000000000000000 <<< 576) |||
    (0x1e52964bd1003e5c23c3db0038a6348ab88013cdccdf8280 <<< 768) |||
    (0x2a6e7d5c6e800cd7ab385e800d6a2500fb8015e4ece46180 <<< 960) |||
    (0x19273ef17a003108a734f9005a829c281f004bf68c0df300 <<< 1152) |||
    (0x23298d11000014dc56d4000061ce25bf00009702197a00 <<< 1344) |||
    (0x18eeb0f8800032c5ea59c000593e3bb6c00044aea58880 <<< 1536) |||
    (0xe59398000000d770670000014d4402000001e34d8e00 <<< 1728) |||
    (0xc000000000012000000000087cc0000 <<< 1920),
    (16, -5), .west⟩

theorem chunk5326 :
    Flat.replay narrow 5326 = some after5326 := by decide +kernel

theorem continued : narrow.run 5326 = some after5326 :=
  (Flat.replay_agrees chunk5326)

theorem tail : BlockCert after5326.state 97 (2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 453) (1, 6) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C453
namespace C198

def contact : Walk :=
  ⟨416,
    (0x6600000000000000000000000000000000000 <<< 84096) |||
    (0x930000000000000000000000000000000000000000000 <<< 84480) |||
    (0x46800 <<< 85056) |||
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
    (3, -3), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x8000000000000 <<< 85440),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨28,
    (0x5000000440000222000011a000024c00001980000000000 <<< 192) |||
    (0xf000001080000204000022e000017a0000 <<< 384) |||
    (0x80000000000000800000000000000000000 <<< 576),
    (3, -3), .north⟩

theorem arrived : Flat.replay checkpoint 198 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(3, -3)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-4, -5),
    (-4, -2), (-4, 1), (-4, 2), (-3, -6), (-3, -5),
    (-3, -4), (-3, 0), (-3, 1), (-3, 3), (-2, -6),
    (-2, -4), (-2, -1), (-2, 0), (-2, 4), (-1, -3),
    (-1, 0), (-1, 1), (-1, 4), (0, -5), (0, -2),
    (0, -1), (0, 0), (0, 4), (1, -6), (1, 4),
    (1, 9), (1, 11), (2, -6), (2, -4), (2, 0),
    (2, 3), (3, -5), (3, -3), (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 28) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after1807 : Walk :=
  ⟨28,
    (0xc6435009e7c480675a6800145f0001ce6000090000006000 <<< 0) |||
    (0x42a2001147a007148c8041ee44060685408babb81f3eed01 <<< 192) |||
    (0xb0f203b3f040126d3805024e8070bcfc049e55406b08a001 <<< 384) |||
    (0x8000000c000000267800e7f8401d2602028 <<< 576),
    (-9, -6), .west⟩

theorem chunk1807 :
    Flat.replay narrow 1807 = some after1807 := by decide +kernel

theorem continued : narrow.run 1807 = some after1807 :=
  (Flat.replay_agrees chunk1807)

theorem tail : BlockCert after1807.state 0 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 198) (3, -3) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C198
namespace C70

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x4400000000000000000000000000000000000 <<< 86592) |||
    (0xec0000000000000000000000000000000000000000000 <<< 86976) |||
    (0xa0000 <<< 87552) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (1, 3), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x2000000000000 <<< 87936),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x200000a00000ec00004400001200001200002400001800 <<< 192) |||
    (0x2000000000002000000000000000000000000000000000 <<< 384),
    (1, 3), .north⟩

theorem arrived : Flat.replay checkpoint 70 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(1, 3)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -3), (-2, 0), (-2, 1),
    (-1, -4), (-1, 1), (0, -4), (0, -2), (0, -1),
    (1, -3), (1, 1), (1, 2), (1, 3), (1, 9),
    (1, 11), (2, 0), (2, 1), (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after459 : Walk :=
  ⟨24,
    (0x9300006600000000000000000000000000000000000000 <<< 0) |||
    (0x1ef1001a4a000540002aa8003fc00012900016080010680 <<< 192) |||
    (0x2000000000002000003000007e6000b790008a3800b4f8 <<< 384),
    (-3, 4), .west⟩

theorem chunk459 :
    Flat.replay narrow 459 = some after459 := by decide +kernel

theorem continued : narrow.run 459 = some after459 :=
  (Flat.replay_agrees chunk459)

theorem tail : BlockCert after459.state 103 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 70) (1, 3) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C70
namespace C399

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
    (0x50e0000000000 <<< 87936) |||
    (0x700800000000000000000 <<< 88320) |||
    (0x46380000000000000000000000000 <<< 88704) |||
    (0xf90000000000000000000000000000000000 <<< 89088) |||
    (0x66000000000000000000000000000000000000000000 <<< 89472) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-8, 3), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x10000000000 <<< 87936),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨30,
    (0xb04000020d0000049800000cc0000000000000000000000 <<< 192) |||
    (0x287800013f400004000000005000001e000001920000 <<< 384) |||
    (0x100000000000000033000001f20000231c0000e01 <<< 576) |||
    (0x10000000 <<< 768),
    (-8, 3), .west⟩

theorem arrived : Flat.replay checkpoint 399 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-8, 3)] = some toggle := by decide +kernel

def black : List Cell := [
    (-9, 4), (-9, 5), (-8, 3), (-8, 5), (-8, 6),
    (-7, 2), (-7, 3), (-7, 5), (-7, 7), (-6, 3),
    (-6, 7), (-5, -4), (-5, -3), (-5, 0), (-5, 2),
    (-5, 3), (-5, 6), (-4, -5), (-4, -2), (-4, 2),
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
  Narrow.sameState (w := 416) (v := 30) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after342 : Walk :=
  ⟨30,
    (0xb04000020d0000049800000cc0000000000000000000000 <<< 192) |||
    (0x7bc40001e0880005872000005900001e180001920000 <<< 384) |||
    (0x1f200010b1c000669f0003ee880016afc00045da00016cd <<< 576) |||
    (0x10330000 <<< 768),
    (-7, 6), .east⟩

theorem chunk342 :
    Flat.replay narrow 342 = some after342 := by decide +kernel

theorem continued : narrow.run 342 = some after342 :=
  (Flat.replay_agrees chunk342)

theorem tail : BlockCert after342.state 99 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 399) (-8, 3) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C399

end Langton.Cai7.T0
