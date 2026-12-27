import SPR.N8.Atlas566.Check40

/-!
# Kernel checks for 930 leaves

The reverse paths use Route. Each node starts with its number of
contractions in the high five bits. The low three bits encode a split
along p, e, u, σ, X, I, M or the final empty-cell test, in that order.
-/

namespace SPR.N8.Atlas566

open Bounds566

set_option Elab.async false
set_option maxRecDepth 5000

-- Each proof decodes the path and checks up to 220 dyadic passes.
set_option maxHeartbeats 40000000

/-- 67 leaves below this path. -/
theorem tile0178 : Checked
    (route [6, 8, 10, 11, 9, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f080a1709170b0a170c090f1717081709170b0a1709170c0b17170a170d170b170a170d170d0d0c,
    0x1f0b1f0e0c09171717170f09170c0d0e0a170c1f1f0c0e0f0f0f1f0e0f090a170c0a08270c0f0f17,
    0x17170f0d0d0c0a27091f0f091f08170b0f170c0f09170a170d170d170d0d0a0c17171f0f0d0f0d0d,
    0x01171717170f0d0d0c17090a1717]) (n := 45)
  decide +kernel

/-- 69 leaves below this path. -/
theorem tile0205 : Checked
    (route [11, 7, 8, 6, 4, 12, 3, 9, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c170f0f080c17170c08170f0c170f0c080f0f080f0b0e0b1f1708170c171708170c0b0c090a0d0b,
    0x170a0c170f170c0a0827170c1f170c080f17170c0a0e0b0f0f0a170c0f0f080f0c0817170e170c0b,
    0x0c0a0f17170f17090f170a170b0c080d0d1f0f1f170c0a0c0f170f0b0a090f1f0f090f0b0a0b1f0f,
    0x011717170c0c2f170f0f0c1f080f0f0a090b]) (n := 45)
  decide +kernel

/-- 2 leaves below this path. -/
theorem tile0210 : Checked
    (route [5, 4, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0117170d]) (n := 45)
  decide +kernel

/-- 53 leaves below this path. -/
theorem tile0309 : Checked
    (route [8, 0, 9, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c170f0c0b0c0d171717170c1f0b0d0c091f0f090b1717170c0d170e170f0c170b09170c170b0c0e,
    0x090a170b170c0a0b0e171f170f0c0c27080f17170c0f0b0a0b0e090d170c0f270e0f0c0b1f1f1717,
    0x010f0f170f0c17090d0e1f2f170f0c0c17170c081f0f170f080f]) (n := 45)
  decide +kernel

/-- 47 leaves below this path. -/
theorem tile0387 : Checked
    (route [10, 6, 5, 13, 12, 4, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c170f080f0c0f080f0c0b0c0a0f170c0f0f0c0c171f0c170f0f0817090c0f0f0a0f0c0c0b0a09,
    0x0f0c0c0f170c170c080b0f1f0c1f17090f0f080f0f0c0a0f170c090c0b1f0f0f0c17090c080f170a,
    0x01170f0f0c0c171f17090c0f170a]) (n := 45)
  decide +kernel

/-- 81 leaves below this path. -/
theorem tile0455 : Checked
    (route [9, 3, 1, 2, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1717170a0f0b091f0d170a0d171709170c170b0c1f17170c09170a0f0f090c0d170f0f080c0c0e08,
    0x08170f17080f0c170a0d090f170f0d090d170b170d170c0f0c0f1717171717090d0f0b170a08090d,
    0x1f170917170e0c0d1f170d170c0c0f0f0d170f0c0d1f0f0a0c0a09170f0f0a0f0f0c0c0e0c0e0f17,
    0x0f0d0f170d0f0d0f1f0e0d091f0c0f0c0f0f0d1f170c0d170f0d0f0c0c170f0c0a0f170d17170c0d,
    0x0117]) (n := 45)
  decide +kernel

/-- 39 leaves below this path. -/
theorem tile0469 : Checked
    (route [4, 8, 11, 6, 0, 2, 3, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x27170c1f170c170b09270f0c0a081717090f0b0d1f0a170d0d0e2f0c1f0b1f1709170a1f0c170b0d,
    0x0117170d1747170c0e081f3737170c080e09270b0f171f0f0f0c171f170c08090d080d0f1f09]) (n := 45)
  decide +kernel

/-- 50 leaves below this path. -/
theorem tile0547 : Checked
    (route [11, 1, 11, 10, 2, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d170d0c170f0c0d0f0f0d0a0d0f0f0e0f170f0e0b0f1f17090b090d17170e0a0f17170e0d0c0d08,
    0x0f0c0f0a0d0f0f170d0d170f0f080f0c0f0f080e0d170a17170e0c0d0b090f0f17090d0f0f0d1717,
    0x010f170d0f0f0f08170c0f0a0d170c0d0f170d17]) (n := 45)
  decide +kernel

/-- 27 leaves below this path. -/
theorem tile0613 : Checked
    (route [0, 8, 10, 3, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x171f0f090a1f1f17090e0c1717170c170a09170f0f09090c0a170f0a1f170c170f0f0c0c0c0e0c0e,
    0x010f1717090a170c0f0f080a170c]) (n := 45)
  decide +kernel

/-- 68 leaves below this path. -/
theorem tile0723 : Checked
    (route [3, 1, 9, 4, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x270b27170d170b09171f17090a1f170b17090d0c0e081f17170c170927080d270b1f2717090c0e0b,
    0x0b0a1f0c1f17170b0c0e0d090f2727090d0f1f0a0d1f0c170f170a170c0d170f0c090d17170d270d,
    0x092f0b0f0f0c0f0e170b0e17170b0f0f0c170917170c0b0e0c0d0f0f170a0d1717170c0a0d0f0f0f,
    0x010f0f0f0c0d1f17170c0e0d0f170a17]) (n := 45)
  decide +kernel

/-- 60 leaves below this path. -/
theorem tile0796 : Checked
    (route [7, 6, 3, 9, 4, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x1f170917170c1f090c0b0f170f081f090d0f0c17170f08170c171f0b090d0f0f090f0f0c0c0c0e0c,
    0x0b0d271f0f0c1f170c09170f0c2709080d0c1f17170c1f09171f0c0b0d0f170f0c170f0c0b0d0c09,
    0x0117170f0e270c0d0f0f0e170f0e0c1f1f0c0817170c0f0f0c08090f170c0f170c090f170c1f0908]) (n := 45)
  decide +kernel

/-- 10 leaves below this path. -/
theorem tile0887 : Checked
    (route [9, 8, 3, 4, 1, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x011f1f17171f0a170e171f0a080d170b0c27090a]) (n := 45)
  decide +kernel

/-- 25 leaves below this path. -/
theorem tile0904 : Checked
    (route [7, 5, 11, 8, 3, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x271f17091f0b0c090f170c1f1f0c08171f0817170a170c0d17170a1717080c0d09171f270c090e0a,
    0x01271f0b1f2f081f0e0c]) (n := 45)
  decide +kernel

/-- 18 leaves below this path. -/
theorem tile0932 : Checked
    (route [11, 7, 4, 8, 7, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x010f270d0f0f170f09080d171709171f1f090d080c0f170d170f0f0d0f170c0d09080a09]) (n := 45)
  decide +kernel

/-- 44 leaves below this path. -/
theorem tile1010 : Checked
    (route [1, 10, 8, 11, 3, 12, 5, 13, 4, 2, 6, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0c0f170c170d170f0d0f0f080f0c0f0d0a0c0f0f0a0f0c0f0c0c1f371f0f0c0c0a170d1f0c0b0e09,
    0x0c1f0f0f080f0c17080a0c1f0c2f17270c170f08170c0c0a0f0c0b270d27170d170c080e27170d0f,
    0x012f170d170c171f]) (n := 45)
  decide +kernel

/-- 42 leaves below this path. -/
theorem tile1012 : Checked
    (route [10, 12, 5, 13, 4, 2, 6, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x17171f0c0c0f0f0f0c0c090b170f0c0c0b0f0c0f0d0a171f170c170f0c0c0b0f0c17170c0f0c0909,
    0x0f170c0f0f0c0f0d17080c0e0b17170d0f0c0c0b0f0c0f1f170f0d0c170f0d0c0b0f0c09170f0f09,
    0x01171f17]) (n := 45)
  decide +kernel

/-- 7 leaves below this path. -/
theorem tile1068 : Checked
    (route [10, 5, 0, 11, 3, 10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x01170f09170f1f0c0a0f170c090c]) (n := 45)
  decide +kernel

/-- 32 leaves below this path. -/
theorem tile1137 : Checked
    (route [1, 9, 1, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0c0c0e08170f0c17170b0f0f0c0c171f0b0f0f0c0c080e090f2f17090a0f0b171f0f0f0c0c0e0c0b,
    0x0127171f0f0f0d0b0c0f0f0c0c0e170f0c1f17170b0b1f0f]) (n := 45)
  decide +kernel

/-- 6 leaves below this path. -/
theorem tile1153 : Checked
    (route [10, 1, 10, 12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x010f0f0c0f0f08170f0c0c0c]) (n := 45)
  decide +kernel

/-- 61 leaves below this path. -/
theorem tile1164 : Checked
    (route [8, 6, 4, 3, 10, 12, 0, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x081f0e0c1727170c081f0c0f0f08170c0e170f0a0d0a0b2f1f0a170c3f0b0c1f0f0c0f0d0f0a0d0d,
    0x0f0f08090c0f0f0f0c081717080f0f08090c170d0a171f0817170c170e0b0f170817170c0b091717,
    0x0f0f170f0f0f0a080c17170c0f0f0c170c0a0b080d17171f080d1f0b1f0c0c0d0f0f081709171708,
    0x010f]) (n := 45)
  decide +kernel

/-- 25 leaves below this path. -/
theorem tile1168 : Checked
    (route [10, 10, 12, 0, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0c0f0f0a0f0c1f090f0f08170f0f080a0c1f170c0f0f08170c0a0c0f170c0f0f08170c0c090e0b0c,
    0x011f1f0f090c0f0f0f08]) (n := 45)
  decide +kernel

/-- 31 leaves below this path. -/
theorem tile1240 : Checked
    (route [11, 13, 6, 2, 1, 4, 7, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0b17090e1f0f090b1f17091f0f0f0817090c0e0f1f0a0f0b17090b082717170e08270f090b090a0d,
    0x0117271f170f090d0a0d171708270b17091f17091717]) (n := 45)
  decide +kernel

/-- 55 leaves below this path. -/
theorem tile1268 : Checked
    (route [2, 8, 11, 6, 0, 2, 8, 0, 1, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0d08271f0d2717170c2f08271f08090d0d0f170c0f0b0b371717170c0e170f0f0c0e091f0b0d0c0b,
    0x09170c0e0d0c0f0f0f0f0d0c0d17170d170c0d0f0f080f0c171f17090d17170b0c0b170f090f0c0c,
    0x010f170f0c0d1717170b0d0f170b0c1f0f0f0a0c090d0f0f0d170d0f170f]) (n := 45)
  decide +kernel

/-- 11 leaves below this path. -/
theorem tile1296 : Checked
    (route [9, 11, 6, 1, 9, 0, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x01171f17090a1f2f0827092f0b0817171727080a0c09]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
