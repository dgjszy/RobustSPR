import SPR.N8.Atlas566.Check37

/-!
# Kernel checks for 999 leaves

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

/-- 19 leaves below this path. -/
theorem tile0013 : Checked
    (route [1, 11, 1, 10, 9, 6, 8, 0, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f170c2f1f0f0d1f0c170f0a090b1f1f1f0c17170c090b0a170f0c0f0f0d1f0a0f0c0b0c0b]) (n := 45)
  decide +kernel

/-- 14 leaves below this path. -/
theorem tile0177 : Checked
    (route [1, 10, 11, 9, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0f270a0c1709170b0a171f0f0c270f0c0f0b0f0d0f0d0d0a0c]) (n := 45)
  decide +kernel

/-- 1 leaves below this path. -/
theorem tile0304 : Checked
    (route [4, 5, 10, 13, 7, 2, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0127]) (n := 45)
  decide +kernel

/-- 3 leaves below this path. -/
theorem tile0341 : Checked
    (route [5, 4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0117170d170a]) (n := 45)
  decide +kernel

/-- 40 leaves below this path. -/
theorem tile0394 : Checked
    (route [3, 13, 5, 6, 4, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0a0f17080f0e1f0c1717081f0c0927170e1f0c0b1f170c0c1f0f0e170c17170c0b1f0c0f0d0a09,
    0x0127170b1f0c17170c0e17170b170c170f0c0e170a0f0d0d27170c0c1f170b170c17170c0e1f0c0f]) (n := 45)
  decide +kernel

/-- 82 leaves below this path. -/
theorem tile0426 : Checked
    (route [2, 2, 3, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170f0f0a0a1f090f170d0c0f0f0f0f0c0c0e0c0e0b170f0a0f0f0c170c0f0f0f0f0c0c0e0c0e0b09,
    0x0f0f0f0c0c0c0b0e1f0f090f0c0f0d0f0c1f2f0f0d0a1709170c170f0c0d0f170c0c0e17170d0f0c,
    0x0817170f0c09170c0d1f0f0f0c090f0f090a0f0f090c0d171f0f0f0c0c0e0c0f0f091f0d0f0b170c,
    0x2709170b0f0d0f0c1f0d170b0f0c0f1f17170c0d0f0a090f0f0d0f170d17091f0c1f0a1f0b091f0c,
    0x01170f0d]) (n := 45)
  decide +kernel

/-- 47 leaves below this path. -/
theorem tile0545 : Checked
    (route [4, 10, 2, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0d170f0c0c0f0f1f0f0c0f0a0d1f0f0c091f0b0d170c0f0f090f0b0f0a0f0c0d0f0d170c080e09,
    0x0d1f0c08170d0f0d0f0f080c171f27080e170b170c170d0f0c0f0d0f1717090f0b0f0a0d170c0f0d,
    0x010f0f0d0f0f0f170c09170d0f0a]) (n := 45)
  decide +kernel

/-- 71 leaves below this path. -/
theorem tile0579 : Checked
    (route [10, 0, 11, 8, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170c0809270e0e170f0f0e0f0c090f170f0909080c0b171708171f0f0e17170e080b091f0c0a0d0d,
    0x0c09170f0c0f0f0e0f0c08171f0b0f170b0e1717090c170f090f0f081709170c0b08091f17170c17,
    0x170f0d0a0c17170d0f0a270c0d0d171f0f0c0d17170c0e0f0f0d0c0f170f08170c0b0f0c0f0f0c0f,
    0x010f170d0f0f170d0d0f17090f0f0f0f0f0a0c09080d]) (n := 45)
  decide +kernel

/-- 58 leaves below this path. -/
theorem tile0662 : Checked
    (route [9, 8, 3, 2, 3, 1, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x1f0c170f0f0f090c1f0b0d1f0d0f170c090a271709170c0c0f1f0c170c0d0f0f0f0f0a0c0e0c080e,
    0x172f0c0a09171f0f0a0c0d1717170a270b0e170c270f0c091f0f0a0d0c170f0f0a0f0f0c0c0e0c0f,
    0x01170f0c170f09170c171f0a0b0e0f0c1727170a0d0d0f0c0f17170a0d17170a170a0d17]) (n := 45)
  decide +kernel

/-- 82 leaves below this path. -/
theorem tile0696 : Checked
    (route [9, 1, 10, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f1f0c17170f0c1f0c0b0c17170a0d170f0c0c0f0f0c17170f0c0c170f0a0d0b170f0c0c090a0e08,
    0x1f170a0f0c17170c0f0f080c0f0f0c0f0c0917170f0c0c170f0d170a0d171f0f0d0c090f0f0c0c0b,
    0x0c1f0d0f0f0c0c080a17170f0c0c170f0a0d0f0f0c0c170f090f0f080f0c0c1f0d0f0f0c0c0a090e,
    0x0f0c170f0c1f0d0f0f0c0c170f0f0c0c0f0f0a0d0f0f0c0c08170f0d170d0f0f0c0c0f0f0d1f0f0c,
    0x0117170a]) (n := 45)
  decide +kernel

/-- 29 leaves below this path. -/
theorem tile0700 : Checked
    (route [2, 7, 8, 10, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c0f170c0c0e08170f0f0f0f0a0c0e0c0a0f0f08170f0c0f0f0f080c0c0e0f0f0f0f0c0c0e0a090e,
    0x01170f0a0f0f0f090f0f0f080c0c0e170f0f]) (n := 45)
  decide +kernel

/-- 13 leaves below this path. -/
theorem tile0702 : Checked
    (route [2, 3, 1, 2, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x01170f0c0f171f0c090f17170c09080f171f0f0f0c0c0e0e0c0e]) (n := 45)
  decide +kernel

/-- 72 leaves below this path. -/
theorem tile0717 : Checked
    (route [7, 8, 9, 4, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f17090f0c0f0f090f0c081f0f0927170c1f0b0b090c0d170f080f0f1709170c0d0f0f0c0c0e0c0e,
    0x170c0a080f17170c0b170f0c090f0f0f0a0f090b0817170c0f0f0c090f0f0c1709081f17080b0b09,
    0x1f090d27170f0f0c0b090d1717090c0f0f080f0e17170e0c17170c0a0f0f09170e0f0f0f080b0c17,
    0x01170f0d1f0f170f0f0b090e171f09080d170c0d0f0c0f0f]) (n := 45)
  decide +kernel

/-- 58 leaves below this path. -/
theorem tile0855 : Checked
    (route [1, 3, 4, 9, 1, 7, 0, 8, 2, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0a0f0b0f090f0b0b081f170f0f170d080f0f0f0f0d0f0b080c09170f0d0f090b0d0c0e17170c0d0a,
    0x0d0a0c0f090f0b0b170f0f090f0b170d0d17170f091f1f0d0c271f0d0f170f0d0f0b0c090b0d0f17,
    0x0117170f0f0f09080f1f0f0b0a080c0d17170f0a0c0d17170f0b170f0a0d0c090f0f170f]) (n := 45)
  decide +kernel

/-- 29 leaves below this path. -/
theorem tile0915 : Checked
    (route [11, 11, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x17170a0a17090c0d090f0f0f090a171717090f0f08170c0a0d0c0f0f090f17270c0a17090b09080a,
    0x01170f0917090f171f170a090c17170f0917]) (n := 45)
  decide +kernel

/-- 50 leaves below this path. -/
theorem tile0953 : Checked
    (route [2, 4, 10, 1, 7, 8, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0c0d0f0f0d17170c0d0a170f170c0917170d0f0a0d170f170d0c0d080b091f171717080b09170a0a,
    0x0f0f0d0f170d0d171709171f090c170f0c0a0d080f170c171f170a0b0d0f0f0d1717090d1717170d,
    0x010f170f0c0d0f0f0917170f0f0c090e0f0a0c0d]) (n := 45)
  decide +kernel

/-- 41 leaves below this path. -/
theorem tile0988 : Checked
    (route [3, 3, 1, 9]) := by
  apply checked (s := stream [
    0x1717170f0f0c0c0e0c0e0c0e0b1f170f0f0f0f0c0c0e0c0e091f1f0f0f0f0f090c0e0f080c0e080c,
    0x0f0b0f090f1f0f0817090d17170f080c1f0917170f091717170f0f0c0c0e0d0c0e0c0e0f0f0c1717,
    0x0137]) (n := 45)
  decide +kernel

/-- 42 leaves below this path. -/
theorem tile0997 : Checked
    (route [0, 2, 1, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170f0c0c09171f0c170f0c0c090e270f0b1727170b1f090a17090c1f17090f0b17090f0c0f0c0c0b,
    0x1f09170f090c0f170b09170f0d0c170f0c1717170b0a0f0f0a0f0d0c0b170f0c0f0c0c1717170c0b,
    0x0117170c]) (n := 45)
  decide +kernel

/-- 26 leaves below this path. -/
theorem tile1057 : Checked
    (route [12, 7, 13, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x17170b170c170b0c0e0d081f170c0f27080f0f0f0c081f170c080c0e1f170c170f0c0b0b090d1f0c,
    0x010f0f0f0f0c0d1f170f0c27]) (n := 45)
  decide +kernel

/-- 31 leaves below this path. -/
theorem tile1081 : Checked
    (route [7, 9, 5, 8, 6, 9, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x1f0f0c0d1f0f0c0f0c0f0d0f0c0c2717091f17091f0a170d0c170d170f0c0d2717090b1f0f0c0c0b,
    0x01171f0c1717170917170c170a170d0c0b0f0d0c1f0d]) (n := 45)
  decide +kernel

/-- 7 leaves below this path. -/
theorem tile1129 : Checked
    (route [11, 8, 11, 3, 2, 1, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x011f271f0b1f170b0827092f0b0a]) (n := 45)
  decide +kernel

/-- 64 leaves below this path. -/
theorem tile1249 : Checked
    (route [6, 9, 8, 4, 7, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x090c0b172f17090c2717091f1717081f090f0b0d17170827090e0c0a1f1737170f090e0c0a090b08,
    0x0b09170f091f0f090f0f081709171717081f090a0c171717082f090a1717090e0e27171f0f090b0e,
    0x0e271f1f08171708090d170f0f08171f1709170f090e0d0c0d0e0a0c0f0f1f17090b0c1737270e0c,
    0x010f1f170e0a1f1f]) (n := 45)
  decide +kernel

/-- 53 leaves below this path. -/
theorem tile1308 : Checked
    (route [9, 1, 7, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0c0f170c17170c0817170c0c0e170f170f0f080c0e0c171708170b0f170f0f080c0e0c0a090e0c0e,
    0x1f170b1f090a0d271f09170b0c080a17171f0c270f2f0a170b0c080a091717090f0c0f1708170c0f,
    0x01170f09171f081f170b090a170c171f08171709170f090c171f]) (n := 45)
  decide +kernel

/-- 67 leaves below this path. -/
theorem tile1328 : Checked
    (route [2, 6, 4, 8, 0, 2, 4, 0, 8, 11, 7, 8, 9]) := by
  apply checked (s := stream [
    0x171f170e0d0f0f0d1717170817170809170f0f08080a0d170f0f091717090f0a080d0e0d0c0e0908,
    0x0f0f0c080c0e0d0f170d0f0f0817091f1717091f1f09080d0c171f0e0f0f0f08170f0c080d0c0a0d,
    0x0f1f0f0f08090f0f080a0d0c17170f0f090f1f09080f0f080a0d0c0e0d090f0f0c170f1f080c0f0f,
    0x010f170f170e0c0d0f170d0f0f0e]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
