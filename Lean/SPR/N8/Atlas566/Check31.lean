import SPR.N8.Atlas566.Check24

/-!
# Kernel checks for 963 leaves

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
theorem tile0060 : Checked
    (route [8, 4, 11, 12, 11, 3, 6, 8, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0f0f170f0b08080f0f0c0f0f0c0917170c0b0f0d0d0c0e0f0f0f0f0f0f0d0d080d080f0d0a0b08,
    0x0d0d171f0a170c080f0f170c0d1717170c0e0f0c080b0e0f0d0d170f0f170c08170f0f0c0b090f0d,
    0x1f0f0d080b1f171f0a0c090f0f17170908080f0d0a0f0f0f0f0c08080f0f080f08170c0f0f0f0c0f,
    0x010f170f0d0f0d0d1f170f0f0d0c]) (n := 45)
  decide +kernel

/-- 89 leaves below this path. -/
theorem tile0077 : Checked
    (route [1, 11, 12, 11, 10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0d0f0a0f0d0f0a0d0f0f0f0f0f080d080d0f0f17170b08170a08170d0f0d0f0a0d090c0e0c080b,
    0x08170d0f0d0f0a0d0b0f170d0f0f0d170f0f080f0d0f0a08090f0d0f0a0d0f170d0f0f0f0f0b0908,
    0x170d0f0d0f0a0d0f0f0f0f17090f0a0d0d08170f0f090f0f0f0c080f0f0c0f0f080f0c08090e170a,
    0x171f0a09080c0f170f0d0d271f27170d080f0d0f0a0d0f0f0f0f17170a08090d080f171709170a08,
    0x01171f0f090f0a0d0f170d0f1f170f0d0a0b]) (n := 45)
  decide +kernel

/-- 34 leaves below this path. -/
theorem tile0139 : Checked
    (route [10, 4, 12, 7, 11, 13, 3, 8, 5, 10, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f090e0f0c0b170d0a2f0d0c0e17170a0f0f090f1f0a0c0f0f0c170d0f0f08170c0f0d0a0c0e09,
    0x0117170c170f0c0f0d0a0f1f0a0f0f0d270f0d0a0c171f170c0b170f]) (n := 45)
  decide +kernel

/-- 33 leaves below this path. -/
theorem tile0203 : Checked
    (route [0, 8, 6, 4, 12, 3, 9, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1f1f0c09171f170c17080a1f0f0c0c0f270f0c0a090b0d0b0f0f0c170f0c0a0f170a170b0f0c0b0c,
    0x010f0f0c17170c0a17170f0c0f0f0b090a1f171f0a17170a0c0a]) (n := 45)
  decide +kernel

/-- 36 leaves below this path. -/
theorem tile0397 : Checked
    (route [3, 6, 5, 13, 4, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f170d171f170c0e08170c0f0d0a1f170c0f27170c0e081f1f080b170c1f17081f0b170c0f0d0a09,
    0x010f27170c0d1f0f0c0f0d0f0a0d1f17170b170c1f170c170a0f0d0d0e08170c]) (n := 45)
  decide +kernel

/-- 25 leaves below this path. -/
theorem tile0483 : Checked
    (route [13, 10, 8, 11, 0, 9, 3, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0a1f1f170d170b0f170c0f0b08270f0b091f0d0a0d2f0c17170f0f0c0f090e0f170c080a270c0d,
    0x010f170f0f091f0f0908]) (n := 45)
  decide +kernel

/-- 11 leaves below this path. -/
theorem tile0484 : Checked
    (route [4, 6, 7, 9, 3, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f17090f0c37170c170f0c0917170f0f0c0c0e0c0e]) (n := 45)
  decide +kernel

/-- 53 leaves below this path. -/
theorem tile0551 : Checked
    (route [8, 10, 4, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x081f0b270f0d0a1f0c17170c170f0d0a170c090b2f2f091f0b170c0b270c0f0f0c0d170f0c0c080e,
    0x0f0f0f0c0f0f0a0f0c0d0f0f0a0a0d1f0c170f0c0d0f0f0c0d170f0c0c0f0f08170c0f0f0c090f0f,
    0x01170f170b080f1f080d17171708170c0e09270b170c0f0c0f0d]) (n := 45)
  decide +kernel

/-- 43 leaves below this path. -/
theorem tile0596 : Checked
    (route [4, 9, 3, 11, 1, 11, 9, 6, 7, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x080d0d0f170d171f170c0d0d0e17170d171f17090d170b0d0f170d1f0d1f170d092f17090b0e0908,
    0x1f08170b17170c0e0d0d0f170d172f1f090d170b0d0f170d1f17090d170f090b0e090f170d0f1f17,
    0x010f0f0d1f1f]) (n := 45)
  decide +kernel

/-- 52 leaves below this path. -/
theorem tile0612 : Checked
    (route [13, 1, 10, 3, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x090c0f1f0c0f1f0c090f1f090c0e0f0f0f0e090a1f0c0a0d0f170927170c0f0f0f0c090a0d170c08,
    0x0f0c1f0f0c1f0b171717090c170b170f0f0c170f0b090c0e0f1f090c0a0f0f0c0f0f0f0a0c090f0f,
    0x010f0f0f090a0f0f090f170c171f0f0c090a0d0e0f0f090c]) (n := 45)
  decide +kernel

/-- 16 leaves below this path. -/
theorem tile0625 : Checked
    (route [13, 8, 2, 9, 7, 8, 6, 4, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x011f0f0c1f1f0b170c171f0b0917170b170c081717091f0c27080b17170b0c0d]) (n := 45)
  decide +kernel

/-- 73 leaves below this path. -/
theorem tile0728 : Checked
    (route [6, 5, 7, 8, 9, 4, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170f0e1f091f17090a080c0f0f0c17093708170b0f0f080f0e17170c0917170c1f09081f0b0c0b09,
    0x0e0a080c0f0f080f170c0b171f0b090f170b1f090f0f0c17090a08170f0f0c170e0b0f0f0f0c0b09,
    0x0f0e170f0e0c0a081717090f17090c17170c0e170f0c170e0a1f17090f170b0c17170c0e17170c1f,
    0x01171f0c0f0f0c1f0b090f0f081f0c0a0f0f0c270b171f0b091f]) (n := 45)
  decide +kernel

/-- 64 leaves below this path. -/
theorem tile0786 : Checked
    (route [11, 7, 10, 9, 1, 6, 2, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0a0e1f0c0d0f171717090b0f17090e0f0a0d1f17170e17170e17170e090b0f1f080a0d0c0e0b090c,
    0x170f0e0a0d0c0b090f0f080f0c0f0f0f081f170e0c170a0d0e170f0f170c170a0d0e17171717090f,
    0x0c0c08170a0d0f0f1717090b170a0d170f17080f170c09170a0f0f090e0d1717171f090b1717090e,
    0x01170f0f0c1f0f0f]) (n := 45)
  decide +kernel

/-- 12 leaves below this path. -/
theorem tile0813 : Checked
    (route [9, 3, 11, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x01172717271709170e0d170f1f0a170e0d082709170b0c0a]) (n := 45)
  decide +kernel

/-- 21 leaves below this path. -/
theorem tile0850 : Checked
    (route [10, 4, 1, 9, 0, 0, 8, 2, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x1f0f170a0f0f0a090c0b1f171f17090c170d0b1f0d1f0a0d1717170f0d0c0f0f0d1f17090c0a0b09,
    0x0117]) (n := 45)
  decide +kernel

/-- 67 leaves below this path. -/
theorem tile0886 : Checked
    (route [10, 2, 8, 3, 4, 1, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0b0a090d0c170f0b0f0d270f0b170d0f0f0a0d0c17170f0d0f0b0c0917170a0f0d17170d0c0a0d08,
    0x171717170a0d0c0d2717170d0c0d0a090f17170b0a17090f0f091f2f0c171f2717080c0a0b0f1f17,
    0x0d0d171f0f0d0a0e0f1f0f09170b0f1f08170d0a0d1f170a0f0f0c170d0d0d0c1717170d1f0b0c0f,
    0x010f170f1f0d0a0d1f17170c0a0f]) (n := 45)
  decide +kernel

/-- 8 leaves below this path. -/
theorem tile0912 : Checked
    (route [10, 10, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x010f0f0f0f08080f0f08090c0f0f0909]) (n := 45)
  decide +kernel

/-- 83 leaves below this path. -/
theorem tile0996 : Checked
    (route [8, 7, 8, 10, 1, 9]) := by
  apply checked (s := stream [
    0x0f0c1f0d0c0f0f0c0c0e081717170c0a0f0f0c0c171f0c0f0c171f170c0c0f0f0c0c0e08090e0a08,
    0x1f0a170f0c0f0f0c0c0e080f0f0a0f0f0a0f0f0c0c0e17170c0f0f0c0c08091f17170c0a0f0c1f17,
    0x090e0a0e08090f170c0f0f0b170f0f0c0c170f0f0c0c080e0a2f0f0c0f0f0a0f0f0a0f0f0c0c0e0f,
    0x0f0f0f0f090f0f0f0a0c09080e0908080f0f09170f0f0c0f170a0f0f09170f0f080c081f0f0f0c0c,
    0x010f0f0f0f08]) (n := 45)
  decide +kernel

/-- 3 leaves below this path. -/
theorem tile1030 : Checked
    (route [12, 11, 11, 13, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x01171f0f090c]) (n := 45)
  decide +kernel

/-- 51 leaves below this path. -/
theorem tile1035 : Checked
    (route [1, 10, 3, 1, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0b0d1708171f270c0e17081f170f091f0c27080c0e0d0a0b17270f0c0e170f0c081717080b170c0c,
    0x170f0817090f0d0d0a0f0f0817091717080b0c0d0e0c171f0c0f270f0f0b0c0a0c082f0f0f170c0f,
    0x01171f1f2717090c0e0a0f0f0b0f0c17170c17170f08]) (n := 45)
  decide +kernel

/-- 28 leaves below this path. -/
theorem tile1109 : Checked
    (route [10, 7, 5, 4, 8, 9, 4, 11, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x1f0f1717080d0c0f0f08170f091f080f0f080e0b0f0f080c0a0d17170c0f17170c0b2f0c0d090e0b,
    0x010f0f0f080c17171f0b17090e271f0c]) (n := 45)
  decide +kernel

/-- 9 leaves below this path. -/
theorem tile1124 : Checked
    (route [13, 4, 3, 2, 1, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0117270d170c2f080f170d0f0b170c09170c]) (n := 45)
  decide +kernel

/-- 29 leaves below this path. -/
theorem tile1184 : Checked
    (route [11, 12, 11, 2, 3, 8, 6, 9, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0d1f370c1f0d0d171f170d0d1f0f090b27090b08171f081f17081f170d37080c0d1f1f081f090b09,
    0x010f17081f1f170d0c370b170d0d0f0f1f0c]) (n := 45)
  decide +kernel

/-- 56 leaves below this path. -/
theorem tile1251 : Checked
    (route [11, 7, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0a090e080c0a27271f0f091f270f0b17090d0c0a370f1f17090b171f170f09080a0b2f090c0e0a09,
    0x0f170e0d17170e171717170e0e0d0a091f17092f171f0d090a171717170e0c0d1f17270c0f170c0e,
    0x011f17091f2717090c0e0f170a17170b09170f090f0f0f090a0f270a090d0817]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
