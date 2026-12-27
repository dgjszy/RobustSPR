import SPR.N8.Atlas566.Check30

/-!
# Kernel checks for 967 leaves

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

/-- 17 leaves below this path. -/
theorem tile0054 : Checked
    (route [10, 1, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0c0f0c0f0d171f0c171f0f0f0c0a0f0f0c090b0c1f0d0f0f0d0f0c0f0c0c0e]) (n := 45)
  decide +kernel

/-- 60 leaves below this path. -/
theorem tile0092 : Checked
    (route [11, 1, 9, 11, 13, 8, 3, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x091f17090b170f0f080a0f0f080f080b170f0c170b090c0f17170c0f0d0a170b0b090c270d170d0d,
    0x1717090f0d0a171f170c0e170f080b0c17170f0d0a081f0f0c17080b1f17170f090c170b0c0e1f1f,
    0x011f1f093f0f0f080f0f080f0b0f0b0f170c0e0d0c27170f0b17090c2f0b090c17370c17270c091f]) (n := 45)
  decide +kernel

/-- 30 leaves below this path. -/
theorem tile0140 : Checked
    (route [11, 12, 7, 11, 13, 3, 8, 5, 10, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x171f0a2709271f0f0d0a1f0f0d1f081f170d0f0d0a0c1f170f0d0a1717080f0f0d0f0d0a0c090b0c,
    0x011f17170a2f090b1f17170f0a0d17170a090b0c]) (n := 45)
  decide +kernel

/-- 5 leaves below this path. -/
theorem tile0225 : Checked
    (route [5, 8, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f170f080d170a170c]) (n := 45)
  decide +kernel

/-- 74 leaves below this path. -/
theorem tile0271 : Checked
    (route [9, 3, 5, 6, 13, 3, 4, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170b0f0c17170c0f0f0c0b170c0f0f08170c0f0f08170c09170c17170c170c0f0c0b0d0e08170c09,
    0x0f0a080f0f08170c170f0c0f0a0a0f17080d0d0f1708171708170c170d0d0b171f170c170b0e0c1f,
    0x0a170b0f0c0f0f080f0f090c17170a0c0f1709170b170f08170b0c170f08170b0c0d0e081f0c0f0f,
    0x010f170d0f0f0c170f0c1f170c0a080f0d0d171f170c0e170b0c0f0f]) (n := 45)
  decide +kernel

/-- 86 leaves below this path. -/
theorem tile0288 : Checked
    (route [10, 4, 12, 7, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c0f0f17080f0d0d171f0c09171708171708090c0e0b0f0f0f0f0f0f090c080d080f0d0a090c0b,
    0x170c0f0f08090f1f080f170f0c08170d0f0d0d0b0f0f170c080f0d0a0c0e170f0f080c0f0f0f080a,
    0x090f270d0f0f170a0f0d0d0f0c080b0f0f0f0c080f0d0a0e170f0f0f0f0809170d080f0d0f0a0d1f,
    0x170c090b0f17090f0f0f0f0f0c080c080f1f08090f0d0f0a0d170f0c1f0f0d0a0f0f08170c0f0f0c,
    0x01171f170f0f090f0d0a0c0f]) (n := 45)
  decide +kernel

/-- 63 leaves below this path. -/
theorem tile0300 : Checked
    (route [8, 10, 5, 13, 0, 2, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0e080f0d0d170f0c170b170f0c08170c170f0c170b170a17170f0c170b0e081f0c0f0d0d0b0e170c,
    0x170d17170c091f0c170f0a0f0c0f0c0a0f0f0a0f0c170f0c170f0c0f0a0a170f0c0f0f080b091f0c,
    0x0d0d170b170c170f0c170f0c0a0f0f0c0f0f080b09170f0c0c0f17170c170f0c090e170c0817170c,
    0x010f0f0f090f]) (n := 45)
  decide +kernel

/-- 24 leaves below this path. -/
theorem tile0352 : Checked
    (route [6, 5, 8, 11, 9, 12, 4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1f1709170a0f0d0d27170e0b171709170b270c1717090f0b1f0c170a0f0d0d170b17170c0f0b0e0c,
    0x011f170f170c080a]) (n := 45)
  decide +kernel

/-- 37 leaves below this path. -/
theorem tile0486 : Checked
    (route [13, 7, 9, 3, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0b0a270c0e0f0f1f0c0a1f0c090d1f1f0c0b0f1f0f09170b0a170c0f270a0f0b270c0d1f0b091f0c,
    0x010f170f1f080f0b0a0d0f17170c170b0d091f271f0d0a0d270c17170c17171f0c17]) (n := 45)
  decide +kernel

/-- 3 leaves below this path. -/
theorem tile0540 : Checked
    (route [4, 13, 7, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0127170d0f0c]) (n := 45)
  decide +kernel

/-- 8 leaves below this path. -/
theorem tile0559 : Checked
    (route [10, 1, 0, 10, 12, 4, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f170c0f170f0d1f0f0f0d0a0c0b0c]) (n := 45)
  decide +kernel

/-- 33 leaves below this path. -/
theorem tile0643 : Checked
    (route [3, 9, 8, 10, 6, 7, 4, 6, 8, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c1f270c1f270c090d172f0c0e0f17170c0d0f170c0e0817271f0c0d0f1f0c0e0f17170c0d08090c,
    0x010f1f1717090c0d1f0e17170c170e081717270c170e0a09170f]) (n := 45)
  decide +kernel

/-- 54 leaves below this path. -/
theorem tile0677 : Checked
    (route [10, 6, 1, 0, 9, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x3f0c171f0f0d0a0f270a0b1f0c090a0f170a17170d0c1f0a0d0c0f170d17170a170c0f0f0c0c0e0c,
    0x170f0f0c170b17090a0f17170f0a0d0d0f0f0a0d0f0f0a0f0f0b0f0f0c0f0d0a0e171f0f0d0a0b08,
    0x011f0f0b17170f0f1709081f0d0d0c0f1f0c0d0f0f170b170d0c090a]) (n := 45)
  decide +kernel

/-- 48 leaves below this path. -/
theorem tile0708 : Checked
    (route [7, 9, 3, 1, 6, 10, 1, 2, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0d0f17170e0e0c1f170c170f0a171708170a1f0f0a0c0e0b090c1f171f09170c0f0f0f090c0c0e0c,
    0x0b0f0f0e171f0e0b0c17170c0a17170c170a0f0f0c0f0e171f0e0c17170c0a0b090d0f171f170e0e,
    0x010f0f1f091f0c0d170f0e1717081f0e]) (n := 45)
  decide +kernel

/-- 44 leaves below this path. -/
theorem tile0807 : Checked
    (route [0, 10, 3, 9, 4, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0b0a2f0c09171f0f090f0b0a1f0f0f0c17091f0b17170c170b080a0c170f0f170c0f0b0a0c090e0d,
    0x0c0a270f17170c0d0c171f0c090e170f0f0b17090a0f1f0f090a1f0b0e1f0f090f170e0b0c0f1f0f,
    0x01170f170d170917]) (n := 45)
  decide +kernel

/-- 25 leaves below this path. -/
theorem tile0930 : Checked
    (route [8, 11, 0, 4, 8, 7, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x090c2f1f090f0f1f08090a1f170a170e1717270a0b17170d170e0a090c08170f1f170d170e09080a,
    0x010f17090f0a0f1f170a]) (n := 45)
  decide +kernel

/-- 71 leaves below this path. -/
theorem tile0978 : Checked
    (route [8, 6, 9, 4, 1, 0, 8, 7, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0d090d1f1f0c270d170f0d17170d0c1f0d090d0f0f170d0d0f0f090f0f0d1f090c170d0d0e0a080c,
    0x0a1f170b0f170d171f1f0d0c170b0d0a172f1f0b0a091f27170d0c270f0b0b1f170b090e17170f17,
    0x170a091f0d0d0a0817171717170e0a0c0d172f170b0a090f1f0d0f170917170e0f170d170d090c0d,
    0x010f0f0d1717090d1717170b17090a0f0f170d0d170f]) (n := 45)
  decide +kernel

/-- 19 leaves below this path. -/
theorem tile0989 : Checked
    (route [1, 10, 3, 1, 9]) := by
  apply checked (s := stream [
    0x010f0f170b0a0f0c1f0f0b17170f0f0c0c0e0c0e0f0f0b170f0f0c0c0e090f0f0b0f0f0c0c08]) (n := 45)
  decide +kernel

/-- 25 leaves below this path. -/
theorem tile1116 : Checked
    (route [9, 0, 8, 9, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x080f0f0c0a0f0f0c091f0f0c0a0f0f0c0f0c09080f170b1f0c090f0f0b1f0c09170f0c0f0f0b0909,
    0x011f2f0c0f0f0c17170c]) (n := 45)
  decide +kernel

/-- 58 leaves below this path. -/
theorem tile1167 : Checked
    (route [8, 11, 3, 10, 12, 0, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170c0e0f17090f0f170c08170f0f080f0a0d090c0e080f17080d0a0b0c1727081f0a170d170a0d0d,
    0x0d0a171f170817170c17090b0e2f1f090f0f0f0d0d2f081f1717080b090c0e0f0f0f090d170f0f08,
    0x010f170f0f1717090d0c080d1717081717080f17080f1f080d0a0b171f0c0f0f170c0817]) (n := 45)
  decide +kernel

/-- 49 leaves below this path. -/
theorem tile1226 : Checked
    (route [11, 7, 6, 8, 2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x1717080f0b0a170f09090d1f0b0b090d1f171f0d170e0c0f171709170e0b2f170f0e091f0b0b090e,
    0x080d0c1f1f271f0e0c0d0a170f0f080a1f2717090c17170e17170e09171f0c17170c09080a0b1f0f,
    0x010f1717170a0d0d1f170917170f09171709]) (n := 45)
  decide +kernel

/-- 20 leaves below this path. -/
theorem tile1258 : Checked
    (route [1, 2, 7, 4, 8, 9, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x01170f09170f0f0c0c0827172708170b0f17170f0f0c0c0e0e0c0e0a170f0c1727170f0c0c0e0a09]) (n := 45)
  decide +kernel

/-- 35 leaves below this path. -/
theorem tile1279 : Checked
    (route [4, 6, 0, 2, 8, 7, 1, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0f0c0c080d0f0f0c170f09170c170f09170c080d27270c0b090f17090f1f1f090d170f0c0c0e0c0e,
    0x010f1f17170b090d0f0c1f0f0c1f0f0f0c090f0f080c170f0c0f170b0917]) (n := 45)
  decide +kernel

/-- 79 leaves below this path. -/
theorem tile1310 : Checked
    (route [9, 6, 8, 7, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x171717091f0c0d1f0c0f0c170f0f090f0f080c0d171f170c0d0c170f0f0c0f0f0c0c0e0c0e0a0809,
    0x17090f0c0f0c0f0f0c0f0f0c0c0f0f0f0c0f0f0c0c0e0c0e0a170f091f0c0f17170f0f0c0c0e0e0c,
    0x0f0f0c0c0f0f0f080f0f0c0c0e0c0e08170f0f170f0f0c0c0e0e0c170f0f170f0f0c0c0e0e0c0917,
    0x010f0f080f0c0f0c0f0f081f0c0f170f0f0c0c0e0c0e0f0f1708170c0d170c0f0c0f17170c0d]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
