import Jobs.M7.T0.Prefix
import FastNarrow

open Langton Langton.Packed Langton.Shared
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace Langton.Cai7.T0

namespace C205

def contact : Walk :=
  ⟨416,
    (0x6600000000000000000000000000000000000 <<< 84096) |||
    (0x930000000000000000000000000000000000000000000 <<< 84480) |||
    (0x1c6800 <<< 85056) |||
    (0x14880000000000 <<< 85440) |||
    (0x510000000000000000000 <<< 85824) |||
    (0x14000000000000000000000000000 <<< 86208) |||
    (0x5e80000000000000000000000000000000000 <<< 86592) |||
    (0x8b8000000000000000000000000000000000000000000 <<< 86976) |||
    (0x81000 <<< 87552) |||
    (0x4200000000000 <<< 87936) |||
    (0x3c0000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (3, -2), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x800000000000000000000 <<< 85824),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨70,
    (0xcc00000000000000000000000000000000000 <<< 1920) |||
    (0xa440000000000000038d0000000000000004980000 <<< 2112) |||
    (0xbd0000000000000000a0000000000000001a2000000000 <<< 2304) |||
    (0x10200000000000000045c0000000000000 <<< 2496) |||
    (0x78000000000000000210 <<< 2688) |||
    (0x10000000000000000000000000000000000100000000000 <<< 3072),
    (3, -2), .east⟩

theorem arrived : Flat.replay checkpoint 205 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(3, -2)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-4, -5),
    (-4, -2), (-4, 1), (-4, 2), (-3, -6), (-3, -5),
    (-3, -4), (-3, 0), (-3, 1), (-3, 3), (-2, -6),
    (-2, -4), (-2, -1), (-2, 0), (-2, 4), (-1, -3),
    (-1, 0), (-1, 1), (-1, 4), (0, -5), (0, -2),
    (0, -1), (0, 0), (0, 4), (1, -6), (1, 4),
    (1, 9), (1, 11), (2, -6), (2, -4), (2, -3),
    (2, -2), (2, 0), (2, 3), (3, -5), (3, -4),
    (3, -2), (3, 1), (3, 2), (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 70) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after8000 : Walk :=
  ⟨70,
    (0x600000000000000000000000000000000000000 <<< 576) |||
    (0xf0120000000000000001680000000000000000c0000000 <<< 768) |||
    (0xe626000000000ca443090000000000079255780000000000 <<< 960) |||
    (0xf0717f2e6800000003f63b2facc000000005e400 <<< 1152) |||
    (0xa3bd1d66000000000781222fd1000000001069894b12 <<< 1344) |||
    (0x6d2ef8a680000000e6e5c872100000000037776660400000 <<< 1536) |||
    (0xefe20000000482eec71c04000000044bc9b677500000001c <<< 1728) |||
    (0x2167fa31c1800000008074ae550a0000000209f204 <<< 1920) |||
    (0x213d80598b00000001a00685196e0000000b0d1f7ff6e8 <<< 2112) |||
    (0xc0058f12000000003dc1aa149c00000001425422d0500000 <<< 2304) |||
    (0x6000000000245624256000000000623bdfc8b0000000001 <<< 2496) |||
    (0x1e4dd607c000000005f334eb75000000001c0e0ff <<< 2688) |||
    (0xdc17540a00000000025a879b4400000000181c1d97900 <<< 2880) |||
    (0x6841c0000000025e1dd9e5000000000535cd1ce0000000 <<< 3072) |||
    (0x3000f24300000000018005b212000000000b7 <<< 3264) |||
    (0x186 <<< 3456),
    (-13, 2), .east⟩

theorem chunk8000 :
    Flat.replay narrow 8000 = some after8000 := by decide +kernel

def after11610 : Walk :=
  ⟨70,
    (0xca0180000000000024f00000000000000061800000000000 <<< 0) |||
    (0x80000000000011e01a00000000000486c0f000000000001d <<< 192) |||
    (0x4273890c00000000012ac0d4000000000003763e4 <<< 384) |||
    (0x6743f02400000000012662f8900000000008a814e4800 <<< 576) |||
    (0x45ddea000000000134e45c280000000003e67a9aa0000000 <<< 768) |||
    (0x4626000000043f6bc2890000000037d479537800000000fc <<< 960) |||
    (0x8775de52e68000000536e5307acc0000001cd9c18 <<< 1152) |||
    (0x2ce4ebd690000000028de682fd10000000027bafd4b12 <<< 1344) |||
    (0x5d7eaefa80000000db7de373600000000298fe667cc00000 <<< 1536) |||
    (0xe0f60000000487d89cc42400000005c7d07c1a500000001f <<< 1728) |||
    (0x216bf721c14000000080e3761509000000020a2ac4 <<< 1920) |||
    (0x212697598ba0000001a17c8319580000000b0b1957f678 <<< 2112) |||
    (0xc4258f0a000000003d806a144400000001428322d0780000 <<< 2304) |||
    (0x24562424a000000000623bdfc930000000001 <<< 2496) |||
    (0x1e4dd607c000000005f334eb75000000001c0ecff <<< 2688) |||
    (0xdc17540a00000000025a879b4400000000181c1d97900 <<< 2880) |||
    (0x6841c0000000025e1dd9e5000000000535cd1ce0000000 <<< 3072) |||
    (0x3000f24300000000018005b212000000000b7 <<< 3264) |||
    (0x186 <<< 3456),
    (2, -27), .west⟩

theorem chunk11610 :
    Flat.replay after8000 3610 = some after11610 := by decide +kernel

theorem continued : narrow.run 11610 = some after11610 :=
  (joinAt 11610
      (Flat.replay_agrees chunk8000)
      (Flat.replay_agrees chunk11610) rfl)

theorem tail : BlockCert after11610.state 100 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 205) (3, -2) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C205
namespace C320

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
    (0x79800000000000000000000000000 <<< 88704) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (2, 4), .south⟩

def toggle : Walk :=
  ⟨416,
    (0x400000000000000000000 <<< 88320),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨52,
    (0x24c00000000001980000000000000000000000000 <<< 960) |||
    (0xf000000000003240000000000582000000000041a000 <<< 1152) |||
    (0x47800000000027e8000000000200000000000000a0000000 <<< 1344) |||
    (0x1e6000000000011d00000000001 <<< 1536) |||
    (0x800000000000000000000000000000 <<< 1728) |||
    (0x80000000 <<< 1920),
    (2, 4), .south⟩

theorem arrived : Flat.replay checkpoint 320 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(2, 4)] = some toggle := by decide +kernel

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
    (2, 3), (2, 4), (2, 5), (3, -5), (3, -2),
    (3, 1), (3, 2), (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 52) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after2727 : Walk :=
  ⟨52,
    (0xc00000000001980000000000000000000000000000000000 <<< 0) |||
    (0x22e80000000007cb000000000071a000000000027 <<< 192) |||
    (0x12a42600000007ae90c0000000b7a6000000001fac00 <<< 384) |||
    (0x2ebb4fc40000073c4e7b40000063f143d80000014a0dc700 <<< 576) |||
    (0x9ce400000594c2204000004418a9440000023decac400000 <<< 768) |||
    (0x149e5c80000001e31604000001962c9440000033b2 <<< 960) |||
    (0x962e00000000056a50000000007efb8000000003f02b0 <<< 1152) |||
    (0xb64000000000ca4400000000179ce00000000102aa000000 <<< 1344) |||
    (0x81e4000000000888e0000000004d3e0000000006 <<< 1536) |||
    (0x8000000000003f0000000000040980 <<< 1728) |||
    (0x80000000 <<< 1920),
    (10, -19), .west⟩

theorem chunk2727 :
    Flat.replay narrow 2727 = some after2727 := by decide +kernel

theorem continued : narrow.run 2727 = some after2727 :=
  (Flat.replay_agrees chunk2727)

theorem tail : BlockCert after2727.state 99 (2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 320) (2, 4) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C320
namespace C289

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
    (0x88200 <<< 87552) |||
    (0x40e0000000000 <<< 87936) |||
    (0x3e4000000000000000000 <<< 88320) |||
    (0x1800000000000000000000000000 <<< 88704) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-5, 2), .east⟩

def toggle : Walk :=
  ⟨416,
    (0x800 <<< 87552),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x9300006600000000000000000000000000000000000000 <<< 0) |||
    (0x40e00088a0008780000280003c0000c900016080010680 <<< 192) |||
    (0x2000000000002000000000000000000000000180003e40 <<< 384),
    (-5, 2), .east⟩

theorem arrived : Flat.replay checkpoint 289 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-5, 2)] = some toggle := by decide +kernel

def black : List Cell := [
    (-7, 2), (-7, 3), (-6, 3), (-6, 4), (-5, -4),
    (-5, -3), (-5, 0), (-5, 1), (-5, 2), (-5, 3),
    (-5, 5), (-4, -5), (-4, -2), (-4, 1), (-4, 5),
    (-3, -6), (-3, -5), (-3, -4), (-3, 0), (-3, 1),
    (-3, 4), (-2, -6), (-2, -4), (-2, -1), (-2, 1),
    (-2, 4), (-1, -2), (-1, -1), (-1, 2), (-1, 4),
    (0, -5), (0, -1), (0, 4), (1, -6), (1, -3),
    (1, -1), (1, 4), (1, 9), (1, 11), (2, -6),
    (2, -3), (2, -2), (2, 3), (3, -5), (3, -2),
    (3, 1), (3, 2), (4, -4), (4, -3)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after880 : Walk :=
  ⟨24,
    (0x9d200065a00000c0000180000000000000000000000000 <<< 0) |||
    (0x9ce340658a00151d0011a9001fe500140e0012840017740 <<< 192) |||
    (0x620000c0ff016b00812801c0a527c0306d814ccb81c56dc <<< 384),
    (-5, -2), .west⟩

theorem chunk880 :
    Flat.replay narrow 880 = some after880 := by decide +kernel

theorem continued : narrow.run 880 = some after880 :=
  (Flat.replay_agrees chunk880)

theorem tail : BlockCert after880.state 0 (-2, -2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 289) (-5, 2) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C289
namespace C129

def contact : Walk :=
  ⟨416,
    (0x18000 <<< 85056) |||
    (0x2400000000000 <<< 85440) |||
    (0x120000000000000000000 <<< 85824) |||
    (0x12000000000000000000000000000 <<< 86208) |||
    (0x5d00000000000000000000000000000000000 <<< 86592) |||
    (0x8a0000000000000000000000000000000000000000000 <<< 86976) |||
    (0x81000 <<< 87552) |||
    (0x4200000000000 <<< 87936) |||
    (0x3c0000000000000000000 <<< 88320) |||
    (0x2000000000000 <<< 90432) |||
    (0x20000000000000000000000000000 <<< 91200),
    (-5, 0), .west⟩

def toggle : Walk :=
  ⟨416,
    (0x80000000000000000000000000000000000 <<< 86592),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0x4200008100008a00005d80001200001200002400001800 <<< 192) |||
    (0x2000000000002000000000000000000000000000003c00 <<< 384),
    (-5, 0), .west⟩

theorem arrived : Flat.replay checkpoint 129 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(-5, 0)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, 0), (-4, 0), (-4, 2), (-3, -2), (-3, -1),
    (-3, 1), (-3, 3), (-2, -3), (-2, 0), (-2, 4),
    (-1, -4), (-1, 0), (-1, 1), (-1, 4), (0, -4),
    (0, -2), (0, -1), (0, 0), (0, 4), (1, -3),
    (1, 4), (1, 9), (1, 11), (2, 0), (2, 3),
    (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after420 : Walk :=
  ⟨24,
    (0x2d00000600000c0000000000000000000000000000000 <<< 0) |||
    (0xf71000f0a000b060005510001f38001f68002ba00018f0 <<< 192) |||
    (0x2000000000002000003000007e6000b790008a3800b4f8 <<< 384),
    (-3, 4), .west⟩

theorem chunk420 :
    Flat.replay narrow 420 = some after420 := by decide +kernel

theorem continued : narrow.run 420 = some after420 :=
  (Flat.replay_agrees chunk420)

theorem tail : BlockCert after420.state 103 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 129) (-5, 0) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C129
namespace C190

def contact : Walk :=
  ⟨416,
    (0x6600000000000000000000000000000000000 <<< 84096) |||
    (0x330000000000000000000000000000000000000000000 <<< 84480) |||
    (0xe6800 <<< 85056) |||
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
    (3, -5), .south⟩

def toggle : Walk :=
  ⟨416,
    (0x800000000000000000000000000000000000000000000 <<< 84480),
    (0, 0), .north⟩

def narrow : Walk :=
  ⟨24,
    (0xb300006600000000000000000000000000000000000000 <<< 0) |||
    (0x4200008100008b80005e8000140000110000088000e680 <<< 192) |||
    (0x2000000000002000000000000000000000000000003c00 <<< 384),
    (3, -5), .south⟩

theorem arrived : Flat.replay checkpoint 190 = some contact := by decide +kernel

theorem masked : Walk.start contact.width [(3, -5)] = some toggle := by decide +kernel

def black : List Cell := [
    (-5, -4), (-5, -3), (-5, 0), (-5, 1), (-4, -5),
    (-4, -2), (-4, 1), (-4, 2), (-3, -6), (-3, -5),
    (-3, -4), (-3, 0), (-3, 1), (-3, 3), (-2, -6),
    (-2, -4), (-2, -1), (-2, 0), (-2, 4), (-1, -3),
    (-1, 0), (-1, 1), (-1, 4), (0, -5), (0, -2),
    (0, -1), (0, 0), (0, 4), (1, -6), (1, -5),
    (1, -4), (1, 4), (1, 9), (1, 11), (2, -6),
    (2, -4), (2, 0), (2, 3), (3, -5), (3, -4),
    (3, 1), (3, 2)]

theorem same : (Shared.flip contact toggle).state = narrow.state :=
  Narrow.sameState (w := 416) (v := 24) (black := black)
    (pos := narrow.pos) (heading := narrow.heading)
    (by decide +kernel) (by decide +kernel)

def after323 : Walk :=
  ⟨24,
    (0x2f30001e600000000000000000000000000000000000000 <<< 0) |||
    (0xf71000f0a000b00000028001bc00024900046080046680 <<< 192) |||
    (0x2000000000002000003000007e6000b790008a3800b4f8 <<< 384),
    (-3, 4), .west⟩

theorem chunk323 :
    Flat.replay narrow 323 = some after323 := by decide +kernel

theorem continued : narrow.run 323 = some after323 :=
  (Flat.replay_agrees chunk323)

theorem tail : BlockCert after323.state 103 (-2, 2) :=
  fastBlock_sound (by decide +kernel)

theorem solvedBranch : Branch (Langton.run checkpoint.state 190) (3, -5) :=
  Narrow.branch arrived masked same continued tail

#print axioms solvedBranch

end C190

end Langton.Cai7.T0
