import Jobs.M7.T0.Prefix
import FastNarrow

open Langton Langton.Packed Langton.Shared
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace Langton.Cai7.T0

namespace C271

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
    (0x3e8000000000000000000 <<< 88320) |||
    (0x800000000000000000000000000 <<< 88704) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-4, 5), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x1000000000000000000000000000 <<< 88704),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨48,
    (0x9300000000006600000000000000000000000000000 <<< 768) |||
    (0x3c0000000000c900000000016080000000010680000 <<< 960) |||
    (0x4100000000008800000000008780000000000280000 <<< 1152) |||
    (0x180000000003e80000 <<< 1344) |||
    (0x2000000000000000000000002000000000000000000 <<< 1536),
    (-4, 5), .east⟩

theorem arrived : Flat.replay checkpoint 271 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-4, 5)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-5, 4),
    (-5, 5), (-4, -5), (-4, -2), (-4, 1), (-4, 3),
    (-4, 5), (-3, -6), (-3, -5), (-3, -4), (-3, 0),
    (-3, 1), (-3, 4), (-2, -6), (-2, -4), (-2, -1),
    (-2, 1), (-2, 4), (-1, -2), (-1, -1), (-1, 2),
    (-1, 4), (0, -5), (0, -1), (0, 4), (1, -6),
    (1, -3), (1, -1), (1, 4), (1, 9), (1, 11),
    (2, -6), (2, -3), (2, -2), (2, 3), (3, -5),
    (3, -2), (3, 1), (3, 2), (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 48) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after7729 : Walk :=
  ⟨48,
    (0xe2a048996000497ce937a00033edf0ce4000007e6007800 <<< 0) |||
    (0x321976e5a00031945f19e0000e4f8eec8000b6144017000 <<< 192) |||
    (0xd83a64be8000585c5ec3c0002d94a640c00007407426400 <<< 384) |||
    (0x92428d51000054c8c498000049e754880000e8e3c433000 <<< 576) |||
    (0x114c1be0000325b752600007a93d6298000b62ea5be800 <<< 768) |||
    (0x59440e0800004a6b51dc00002730b74400000a4c062000 <<< 960) |||
    (0x9538b00000006196b0000019c486f0000032cad05000 <<< 1152) |||
    (0xe68560000000df9e60000000eeeaa0000000e76bd000 <<< 1344) |||
    (0x26094200000023bc47000000270705000000120ef4000 <<< 1536) |||
    (0x1f96b00000002c94f0000000218c70000000205534000 <<< 1728) |||
    (0x1e00000000002100000000010380000000cd9f8000 <<< 1920),
    (16, -12), .north⟩

theorem chunk7729 :
    Flat.replay narrow 7729 = some after7729 := by decide +kernel

theorem continued : narrow.run 7729 = some after7729 :=
  (Flat.replay_agrees chunk7729)

theorem tail : BlockCert after7729.state 103 (2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 271) (-4, 5) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C271
namespace C203

def contact : Walk :=
  ⟨416,
    (0x6600000000000000000000000000000000000 <<< 84096) |||
    (0x930000000000000000000000000000000000000000000 <<< 84480) |||
    (0x1c6800 <<< 85056) |||
    (0x10880000000000 <<< 85440) |||
    (0x110000000000000000000 <<< 85824) |||
    (0x14000000000000000000000000000 <<< 86208) |||
    (0x5e80000000000000000000000000000000000 <<< 86592) |||
    (0x8b8000000000000000000000000000000000000000000 <<< 86976) |||
    (0x81000 <<< 87552) |||
    (0x4200000000000 <<< 87936) |||
    (0x3c0000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (2, -3), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x4000000000000 <<< 85440),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨42,
    (0xe3400000001260000000033000000000000000000 <<< 576) |||
    (0x117000000002f400000000280000000008800000002910 <<< 768) |||
    (0x1e000000000840000000040800000 <<< 960) |||
    (0x400000000000000000000000000000000 <<< 1152) |||
    (0x400000 <<< 1344),
    (2, -3), .west⟩

theorem arrived : Flat.replay checkpoint 203 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(2, -3)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-4, -5),
    (-4, -2), (-4, 1), (-4, 2), (-3, -6), (-3, -5),
    (-3, -4), (-3, 0), (-3, 1), (-3, 3), (-2, -6),
    (-2, -4), (-2, -1), (-2, 0), (-2, 4), (-1, -3),
    (-1, 0), (-1, 1), (-1, 4), (0, -5), (0, -2),
    (0, -1), (0, 0), (0, 4), (1, -6), (1, 4),
    (1, 9), (1, 11), (2, -6), (2, -4), (2, -3),
    (2, 0), (2, 3), (3, -5), (3, -4), (3, 1),
    (3, 2), (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 42) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after3052 : Walk :=
  ⟨42,
    (0x2fba0000000e130000000121800000003000000000000000 <<< 0) |||
    (0x8a5fe0e000207c06900004e60e340000c0007c8000000 <<< 192) |||
    (0xeba7100003a99f6c000172032a00009b4659000021fc0298 <<< 384) |||
    (0x400006f29a100002dbdf7400008963830000125689400000 <<< 576) |||
    (0x29a28300000940b7200002b893040000b227b10000173746 <<< 768) |||
    (0x380000014b3e0000004821000000fd3f8000006014a00000 <<< 960) |||
    (0x40000000018060000000b724000000502 <<< 1152) |||
    (0x400000 <<< 1344),
    (-10, -13), .west⟩

theorem chunk3052 :
    Flat.replay narrow 3052 = some after3052 := by decide +kernel

theorem continued : narrow.run 3052 = some after3052 :=
  (Flat.replay_agrees chunk3052)

theorem tail : BlockCert after3052.state 0 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 203) (2, -3) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C203
namespace C276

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
    (0x41c0000000000 <<< 87936) |||
    (0x3f0000000000000000000 <<< 88320) |||
    (0x1800000000000000000000000000 <<< 88704) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-6, 4), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x4000000000000000000 <<< 88320),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨34,
    (0x78000000648000002c100000083400000126000000330 <<< 384) |||
    (0x30000001fa000000838000004400000010f000000014000 <<< 576) |||
    (0x4000000000000000000000000000000000 <<< 768) |||
    (0x400 <<< 960),
    (-6, 4), .north⟩

theorem arrived : Flat.replay checkpoint 276 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-6, 4)] = some toggle := by decide +kernel

def black : List Cell := [
    (-6, 3), (-6, 4), (-5, -4), (-5, -3), (-5, 0),
    (-5, 1), (-5, 3), (-5, 5), (-4, -5), (-4, -2),
    (-4, 1), (-4, 3), (-4, 4), (-4, 5), (-3, -6),
    (-3, -5), (-3, -4), (-3, 0), (-3, 1), (-3, 4),
    (-2, -6), (-2, -4), (-2, -1), (-2, 1), (-2, 4),
    (-1, -2), (-1, -1), (-1, 2), (-1, 4), (0, -5),
    (0, -1), (0, 4), (1, -6), (1, -3), (1, -1),
    (1, 4), (1, 9), (1, 11), (2, -6), (2, -3),
    (2, -2), (2, 3), (3, -5), (3, -2), (3, 1),
    (3, 2), (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 34) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after2257 : Walk :=
  ⟨34,
    (0x81f000001f980000000000000000000000000000000000 <<< 0) |||
    (0x40009658a405e2376081c681782024c109080660401a000 <<< 192) |||
    (0x3252446016fb22300495668000a2914e0027dc97001d434 <<< 384) |||
    (0xf5441000c50cc400201e1900087c384002d6771006b47534 <<< 576) |||
    (0x300007e7f200030c25c001632c900044977c00096c108002 <<< 768) |||
    (0x4c3 <<< 960),
    (7, -6), .east⟩

theorem chunk2257 :
    Flat.replay narrow 2257 = some after2257 := by decide +kernel

theorem continued : narrow.run 2257 = some after2257 :=
  (Flat.replay_agrees chunk2257)

theorem tail : BlockCert after2257.state 0 (2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 276) (-6, 4) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C276
namespace C37

def contact : Walk :=
  ⟨416,
    (0x10000 <<< 85056) |||
    (0x1400000000000 <<< 85440) |||
    (0xa0000000000000000000 <<< 85824) |||
    (0x22000000000000000000000000000 <<< 86208) |||
    (0x2400000000000000000000000000000000000 <<< 86592) |||
    (0x1c0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-1, -4), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x8000 <<< 85056),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x1c00002400002200000a00001400001800 <<< 192) |||
    (0x2000000000002000000000000000000000000000000000 <<< 384),
    (-1, -4), .west⟩

theorem arrived : Flat.replay checkpoint 37 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-1, -4)] = some toggle := by decide +kernel

def black : List Cell := [
    (-3, -2), (-3, -1), (-2, -3), (-2, 0), (-2, 1),
    (-1, -4), (-1, -2), (-1, 1), (0, -4), (0, -3),
    (0, 1), (1, -1), (1, 0), (1, 9), (1, 11)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after464 : Walk :=
  ⟨24,
    (0x9480005e80003300000600000000000000000000000000 <<< 0) |||
    (0xf71000f0a000b000006280003c0000bd0000f480008480 <<< 192) |||
    (0x2000000000002000003000007e6000b790008a3800b4f8 <<< 384),
    (-3, 4), .west⟩

theorem chunk464 :
    Flat.replay narrow 464 = some after464 := by decide +kernel

theorem continued : narrow.run 464 = some after464 :=
  (Flat.replay_agrees chunk464)

theorem tail : BlockCert after464.state 103 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 37) (-1, -4) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C37
namespace C168

def contact : Walk :=
  ⟨416,
    (0x600000000000000000000000000000000000 <<< 84096) |||
    (0x30000000000000000000000000000000000000000000 <<< 84480) |||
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
    (-2, -4), .north⟩

def toggle : Walk :=
  ⟨416,
    (0x4000 <<< 85056),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x300000600000000000000000000000000000000000000 <<< 0) |||
    (0x4200008100008b80005e80001400001100002080001e80 <<< 192) |||
    (0x2000000000002000000000000000000000000000003c00 <<< 384),
    (-2, -4), .north⟩

theorem arrived : Flat.replay checkpoint 168 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-2, -4)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-4, -5),
    (-4, -2), (-4, 1), (-4, 2), (-3, -6), (-3, -5),
    (-3, -4), (-3, 0), (-3, 1), (-3, 3), (-2, -6),
    (-2, -4), (-2, -1), (-2, 0), (-2, 4), (-1, -4),
    (-1, 0), (-1, 1), (-1, 4), (0, -4), (0, -2),
    (0, -1), (0, 0), (0, 4), (1, -3), (1, 4),
    (1, 9), (1, 11), (2, 0), (2, 3), (3, 1),
    (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after349 : Walk :=
  ⟨24,
    (0xed00005a00003c00000000000000000000000000000000 <<< 0) |||
    (0xf71000f0a000b000006280003c00002d0000528000ca80 <<< 192) |||
    (0x2000000000002000003000007e6000b790008a3800b4f8 <<< 384),
    (-3, 4), .west⟩

theorem chunk349 :
    Flat.replay narrow 349 = some after349 := by decide +kernel

theorem continued : narrow.run 349 = some after349 :=
  (Flat.replay_agrees chunk349)

theorem tail : BlockCert after349.state 103 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 168) (-2, -4) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C168

end Langton.Cai7.T0
