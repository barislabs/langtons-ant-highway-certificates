import Jobs.M7.T0.Prefix
import FastNarrow

open Langton Langton.Packed Langton.Shared
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace Langton.Cai7.T0

namespace C27

def contact : Walk :=
  ⟨416,
    (0x800000000000 <<< 85440) |||
    (0xa0000000000000000000 <<< 85824) |||
    (0x2e000000000000000000000000000 <<< 86208) |||
    (0x2400000000000000000000000000000000000 <<< 86592) |||
    (0x1c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-2, -3), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x400000000000 <<< 85440),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨64,
    (0xc000000000000000000000000000000000000000 <<< 1728) |||
    (0x24000000000000002e000000000000000a0000000 <<< 1920) |||
    (0x1c0000000 <<< 2112) |||
    (0x20000000000000000000000000000000000000000 <<< 2496) |||
    (0x2000000000000000000000000 <<< 2688),
    (-2, -3), .west⟩

theorem arrived : Flat.replay checkpoint 27 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-2, -3)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -3), (-2, -1), (-2, 0),
    (-2, 1), (-1, -3), (-1, -2), (-1, -1), (-1, 1),
    (0, 1), (1, -1), (1, 0), (1, 9), (1, 11)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 64) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after8000 : Walk :=
  ⟨64,
    (0x300000000000000060000000000000000000000 <<< 576) |||
    (0x104ece000000000009f060000000000006052800000 <<< 768) |||
    (0x264a44000000000086c0a800000000017a45d00000 <<< 960) |||
    (0x786c60c000000000227c3a200000000015619720000 <<< 1152) |||
    (0x26664235e000000019a6cd95a0000000007f701580000 <<< 1344) |||
    (0x50412a4bb00000004e5a2be4500000004189864800000 <<< 1536) |||
    (0x9731fb80100000005b047b3d4000000061bac8cec0000 <<< 1728) |||
    (0x11c872a78e000000106caf1912000000114159d8110000 <<< 1920) |||
    (0x619e33d998000000ca4d4fed680000016a8c29b630000 <<< 2112) |||
    (0x2c0e8f188000000070ba4892800000006785d4df8000 <<< 2304) |||
    (0x526bf32600000000439ff29900000000243e3b208000 <<< 2496) |||
    (0x15430300000000000661bc80000000002e5d44700000 <<< 2688) |||
    (0x18000000000000002d00000000000000240180000000 <<< 2880) |||
    (0xc0000000000 <<< 3072),
    (16, 1), .east⟩

theorem chunk8000 :
    Flat.replay narrow 8000 = some after8000 := by decide +kernel

def after16000 : Walk :=
  ⟨64,
    (0x16800000000000000300000000000000060000000000 <<< 0) |||
    (0xf009000bf40000005f560006180000003348000030000 <<< 192) |||
    (0x3253800d8000000047b98014e8000000fa08801224000 <<< 384) |||
    (0x46aab8bfe800000047a793d298000000223b8cfc90000 <<< 576) |||
    (0x1bfac19c46000000673a6167ec00000075072fd630000 <<< 768) |||
    (0x566ad4468a0000006f1615f8490000001c74e9d66d000 <<< 960) |||
    (0x5fc1287c3a00000000a7f1ff4800000001e1de8858000 <<< 1152) |||
    (0x26c8e91989200000132ff9847bf0000009f8bc2f287000 <<< 1344) |||
    (0x6cf48e2a420000012527ef8ab2000002d54353e3aa000 <<< 1536) |||
    (0x38d751e5de6f0000122d66c4c09e00000c4dbfa3c14e000 <<< 1728) |||
    (0x962b55c5971c00000e6e2b3194740002f6643b428a0000 <<< 1920) |||
    (0x5628f323938000006685e1a2cdb0000009d224bf6f4800 <<< 2112) |||
    (0x2acd18a988000001c8b682b9280000022fa41dedf8000 <<< 2304) |||
    (0x1d7899e60000000003a32319000000016af1e1208000 <<< 2496) |||
    (0x1a79f5870000000005e9015d0000000003a01d4700000 <<< 2688) |||
    (0x41ab818000000000418d0f0c00000000278f91b200000 <<< 2880) |||
    (0x3e510000000000005877800000000000426e800000000 <<< 3072) |||
    (0x2700000000000001b8a000000000 <<< 3264),
    (10, 19), .west⟩

theorem chunk16000 :
    Flat.replay after8000 8000 = some after16000 := by decide +kernel

def after16465 : Walk :=
  ⟨64,
    (0x16800000000000000300000000000000060000000000 <<< 0) |||
    (0xf009000bf40000005f560006180000003348000030000 <<< 192) |||
    (0x3253800d8000000047b98014e8000000fa08801224000 <<< 384) |||
    (0x46aab8bfe800000047a793d298000000223b8cfc90000 <<< 576) |||
    (0x1bfac19c46000000673a6167ec00000075072fd630000 <<< 768) |||
    (0x566ad4468a0000006f1615f8490000001c74e9d66d000 <<< 960) |||
    (0x5fc1287c3a00000000a7f1ff4800000001e1de8858000 <<< 1152) |||
    (0x26c8e91989200000132ff9847bf0000009f8bc2f287000 <<< 1344) |||
    (0x6cf48e2a420000012527ef8ab2000002d54353e3aa000 <<< 1536) |||
    (0x38d751e5de6f0000122d66c4c09e00000c4dbfa3c14e000 <<< 1728) |||
    (0x962b55c5971c00000e6e2b3194740002f6643b428a0000 <<< 1920) |||
    (0x5628f323938000006685e1a2cdb0000009d224bf6f4800 <<< 2112) |||
    (0x2acd18a988000001c8b682b9280000022fa41dedf8000 <<< 2304) |||
    (0x1de499e60000000003bb2319000000016af1e1208000 <<< 2496) |||
    (0x1a7a8d780000000005eb71750000000003a85d4700000 <<< 2688) |||
    (0x41aa863c80000000418cdd31c0000000278f490740000 <<< 2880) |||
    (0x3e51f280000000005873440000000000426ffff300000 <<< 3072) |||
    (0x1030800000000002022080000000001be3a38000000 <<< 3264) |||
    (0x660000000000000f990000000 <<< 3456),
    (-8, 14), .north⟩

theorem chunk16465 :
    Flat.replay after16000 465 = some after16465 := by decide +kernel

theorem continued : narrow.run 16465 = some after16465 :=
  (joinAt 16465
      (joinAt 16000
      (Flat.replay_agrees chunk8000)
      (Flat.replay_agrees chunk16000) rfl)
      (Flat.replay_agrees chunk16465) rfl)

theorem tail : BlockCert after16465.state 0 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 27) (-2, -3) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C27
namespace C81

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x4400000000000000000000000000000000000 <<< 86592) |||
    (0x8c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0xa0000 <<< 87552) |||
    (0x5000000000000 <<< 87936) |||
    (0x100000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (1, 4), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x200000000000000000000 <<< 88320),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨28,
    (0x48000004800000900000060000000000000000000000000 <<< 192) |||
    (0xc000001400000280000023000001100000 <<< 384) |||
    (0x80000000000000800000000000000000000 <<< 576),
    (1, 4), .east⟩

theorem arrived : Flat.replay checkpoint 81 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(1, 4)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -3), (-2, 0), (-2, 1),
    (-1, -4), (-1, 1), (0, -4), (0, -2), (0, -1),
    (0, 3), (0, 4), (1, -3), (1, 2), (1, 4),
    (1, 9), (1, 11), (2, 0), (2, 3), (3, 1),
    (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 28) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after1015 : Walk :=
  ⟨28,
    (0x5500000348000016800000f0000006000000000000000 <<< 0) |||
    (0x1c5800031040005c4e0004ae900022df8001473800027900 <<< 192) |||
    (0x248000306000039e0000301800030480002d400001540000 <<< 384) |||
    (0xcc000007a000000f000008300002d9000059e80004 <<< 576) |||
    (0x6 <<< 768),
    (-6, -6), .north⟩

theorem chunk1015 :
    Flat.replay narrow 1015 = some after1015 := by decide +kernel

theorem continued : narrow.run 1015 = some after1015 :=
  (Flat.replay_agrees chunk1015)

theorem tail : BlockCert after1015.state 99 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 81) (1, 4) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C81
namespace C55

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x1400000000000000000000000000000000000 <<< 86592) |||
    (0x3c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (2, 1), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x400000000000000000000000000000000000000000000 <<< 86976),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x7c00001400001200001200002400001800 <<< 192) |||
    (0x2000000000002000000000000000000000000000000000 <<< 384),
    (2, 1), .east⟩

theorem arrived : Flat.replay checkpoint 55 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(2, 1)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -3), (-2, 0), (-2, 1),
    (-1, -4), (-1, 1), (0, -4), (0, -2), (0, -1),
    (0, 0), (0, 1), (1, -3), (1, 1), (1, 9),
    (1, 11), (2, 1)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after458 : Walk :=
  ⟨24,
    (0x9300006600000000000000000000000000000000000000 <<< 0) |||
    (0x217100120a0007800007a80009c0000c900016080010680 <<< 192) |||
    (0x200000000000200000c000012660027f90022238021cf8 <<< 384),
    (-3, 4), .west⟩

theorem chunk458 :
    Flat.replay narrow 458 = some after458 := by decide +kernel

theorem continued : narrow.run 458 = some after458 :=
  (Flat.replay_agrees chunk458)

theorem tail : BlockCert after458.state 103 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 55) (2, 1) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C55
namespace C54

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x1400000000000000000000000000000000000 <<< 86592) |||
    (0x1c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (1, 1), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x200000000000000000000000000000000000000000000 <<< 86976),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x3c00001400001200001200002400001800 <<< 192) |||
    (0x2000000000002000000000000000000000000000000000 <<< 384),
    (1, 1), .north⟩

theorem arrived : Flat.replay checkpoint 54 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(1, 1)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -3), (-2, 0), (-2, 1),
    (-1, -4), (-1, 1), (0, -4), (0, -2), (0, -1),
    (0, 0), (0, 1), (1, -3), (1, 1), (1, 9),
    (1, 11)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after341 : Walk :=
  ⟨24,
    (0xa2e000912001ca0001d180012120011e200098400067800 <<< 192) |||
    (0x20000000000020000000000600000c0000169800122400 <<< 384),
    (6, 1), .east⟩

theorem chunk341 :
    Flat.replay narrow 341 = some after341 := by decide +kernel

theorem continued : narrow.run 341 = some after341 :=
  (Flat.replay_agrees chunk341)

theorem tail : BlockCert after341.state 0 (2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 54) (1, 1) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C54

end Langton.Cai7.T0
