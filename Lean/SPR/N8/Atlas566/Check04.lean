import SPR.N8.Atlas566.Route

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

/-- 52 leaves below this path. -/
theorem tile0024 : Checked
    (route [2, 13, 8, 0, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170a17090f0f0b0f0a0a0f0c0b090b0f0f0f090f0a170f0a090e0f0c0f0b0f0c0f0b0b170c090f0d,
    0x0f0f080f0c0b0e09170c17170a0f0917170f0f090f0c0b0f0a0d0f0c0f0f0f0d0f0c080a17170a0f,
    0x010f0f0d0f0a1f0f0c170f0c0f0a0f0f0f0d0d0f0c0f0a0b]) (n := 45)
  decide +kernel

/-- 17 leaves below this path. -/
theorem tile0052 : Checked
    (route [10, 11, 12, 11, 6, 3, 1, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0127171f0a0c171f0a090f1f0f170d0c0d0f0f0d17170d0b0a0f0f0c0f0f0d0a090c]) (n := 45)
  decide +kernel

/-- 28 leaves below this path. -/
theorem tile0146 : Checked
    (route [0, 8, 11, 13, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0a090b0f0f0d0d0d0f0f0a0f0d1f0f0d090c0f0f09170a0f0d270f0d0f17090f0d0a1f0f0b0c090a,
    0x011717091f0f0f090917170f0d0a1727]) (n := 45)
  decide +kernel

/-- 77 leaves below this path. -/
theorem tile0188 : Checked
    (route [1, 4, 12, 6, 3, 2, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0f0f0c1f0f0c0a1f0f0c0f0f0a0f0c0f0c0b171709170c1f0f0d17080f0c0b0a0d170f0a0c080b,
    0x0d0f0f0f0f09170c080d17170c170c0f0f0a0f0c0917170f0c0e1f0f0c09170c0b0f0d0d0a2f0f0c,
    0x0d0f0f0c0f0f0a080f0f0c09171f170c0e0f0f08170c0a0f17170b0e170c090b170f09170c270b0c,
    0x0117170c1f0f0f0a0c0a1f170f0c0a090f170a170c0f0f0a0f0c090c0f0f1f170c08]) (n := 45)
  decide +kernel

/-- 3 leaves below this path. -/
theorem tile0281 : Checked
    (route [12, 3, 4, 11, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f1f080d]) (n := 45)
  decide +kernel

/-- 54 leaves below this path. -/
theorem tile0294 : Checked
    (route [3, 8, 11, 12, 10, 4, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x17080b170c171708170f0c0e170c0a170f08170c1717080a170c091f170e1f0a170c0b0d0e081f0c,
    0x0d0a1f170c2f0a092f0b1f0c0d0e0f1f170b0f0c0e1f1f0a1f0b170c0f0f0a170b170c0917170817,
    0x011727170b0e170c0f171708170e1f170a091f0b0d1f0c27170e2f0f]) (n := 45)
  decide +kernel

/-- 25 leaves below this path. -/
theorem tile0301 : Checked
    (route [12, 13, 0, 2, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x08170c0d170f0b0f0c080f0f080f0c0b0d17170f0f0c0e170c170f0b0f0c090d170f0c0b090e170c,
    0x01170f090f080f0f0f0f]) (n := 45)
  decide +kernel

/-- 1 leaves below this path. -/
theorem tile0344 : Checked
    (route [5, 5, 11, 10, 2, 12, 4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0117]) (n := 45)
  decide +kernel

/-- 67 leaves below this path. -/
theorem tile0428 : Checked
    (route [6, 8, 9, 2, 3, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x17091f0d0a0f1f0c0b1f170f0a0d0c090f170a1709370c0b0f0f0c0f0a170f0f090d0f170c0c0e0c,
    0x0d0a09170f0d17091f170d1f0c0f1f0a090c0e1727170d0a0b1f0c0f0f0c170a170c0d080f170a2f,
    0x0b270a0d171f0c17170c0a0d1f170b170c1f170a0d0c0f0f0f0f090a081f0f0a0d270c1727170c0f,
    0x010f0f0f090f0b170a0d0f170a0f]) (n := 45)
  decide +kernel

/-- 57 leaves below this path. -/
theorem tile0434 : Checked
    (route [2, 2, 3, 8, 10, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0908170a0f0d0f0c0f0d0f0c0f170c0f1717170b090f0a0d170c170a081f0d0f0d0f0f0c0c0e0b09,
    0x0f0a170f0c0c0e080f0f0d0f0c0f0d0f0c0f0f1709170f0c0c0f0a08170d0f0d0f0f0c0c0e0f0f0f,
    0x011f0f0f0d0f0c0f0a0f170c0c0e0f0f0c0f0d0f0d0f0a0f0d0f0c0f1f0d0f0d0f0d]) (n := 45)
  decide +kernel

/-- 66 leaves below this path. -/
theorem tile0444 : Checked
    (route [1, 9, 3, 8, 10, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c1f0f0b170f0d170a0d1f0c0a0f0c0f0f1f0c170b0a1f17370a1f0c0a0c1f1f0f0f0c0c0e0c0e0b,
    0x0b0a0b170c170f0c170c080f170c170c091f170b0f0a0f0d0f0a0f0d0d0a0c170f0a170c0c0e0f17,
    0x0d0f0f0a0a0d0f0c171f171f170d0b0f0f0b090a0c0f0f0a0f0b0f0f0f0d0a170b0c0f0f0a0f170f,
    0x0117170c17170a0c0f170a1f]) (n := 45)
  decide +kernel

/-- 37 leaves below this path. -/
theorem tile0482 : Checked
    (route [11, 6, 10, 8, 11, 0, 9, 3, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d17090a0f0b17170f1708170d0a170f0d0e170b0d170d0c08170f0f1f0f090d0a170d170b0c090a,
    0x010f0f17270c0a1709170b0c0f091717170d0a170b171f0f0d0f0b0d170d0c171717]) (n := 45)
  decide +kernel

/-- 77 leaves below this path. -/
theorem tile0496 : Checked
    (route [8, 12, 4, 9, 11, 6, 3, 0, 1, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d170b0a0f1708171708170c17170c0e0f1f0f0d0a090d172f0a0b0c0e171f170c170b0e170c0c0b,
    0x0c0f0f170c0f0d0d270c0f170f0d0f09170c0a080e17170f170e17090a170c0a0b1717170f09170d,
    0x0d0a0b170f0f0f0c0a0b090c0e0d1f170f0f0a0b0f170a090e1f0c0f1f0a0f0f0a09170c080c1f0f,
    0x010f17170c080f0f0c0f170a17170f0c0a17170c090b0e0f2f0b27091f0f0f0c1f17]) (n := 45)
  decide +kernel

/-- 57 leaves below this path. -/
theorem tile0532 : Checked
    (route [4, 6, 7, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0a0f0d0f0c081f0f0a0f0c170f0c0f0d0f0c08091f0f0d17170a0f0c170f090d0f0f0c0c0e0b0a,
    0x0d0f0f080c09171f0d0f0c0f0c17170a0f0c17270d170c27090d0f0f0c0c0e0b170f0a1f0c0f0f0a,
    0x01170f0a0f0d0f0f0a0f0c0f0d0f0f0a0c170f0c0f0c0f0d0f0c080e1f0f0c0f0c0f]) (n := 45)
  decide +kernel

/-- 13 leaves below this path. -/
theorem tile0751 : Checked
    (route [12, 4, 9, 7, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x010f170d0f1f0d0f1f0d1f0b090f270d17171709270b0d090e0d]) (n := 45)
  decide +kernel

/-- 12 leaves below this path. -/
theorem tile0794 : Checked
    (route [13, 7, 2, 4, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x011f1717080f0c1f170a17170f09170a0e170c0b090d0f0c]) (n := 45)
  decide +kernel

/-- 77 leaves below this path. -/
theorem tile0803 : Checked
    (route [1, 5, 7, 2, 4, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f17090c170f1f090e0f0f090c08170f090f0a0f0f0f080f0b090f0f081f090f0f080a080c0e0a0b,
    0x0a0b1f1f0c17170c081f0f0f0b0c09270b1f170f0f081f080a17170809170b0c0e170f0f0f0b090e,
    0x0f0f0b090f0f0f0a0f0e0b17170e08171f170e0b090c0e0f0f080f090f0f09080f0f0f080f080b09,
    0x01170f0f080e0f0f08090f0f080a171f17080e170c0f0f0f0c0e0f0c09170f0f080b]) (n := 45)
  decide +kernel

/-- 62 leaves below this path. -/
theorem tile0943 : Checked
    (route [7, 4, 10, 1, 0, 8, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0d0d0b170f0d170c0f0a0d0f0f0a0f0f09170f0f0d0f0a0d0b17170c0d0b090f170f0f0d09090a0a,
    0x1f0f091f0a170f090d0d0a0c170f0f0a0a270f0f0f090c17170c170d0d0a0b090f0f09170f0a0f0f,
    0x0f170a0f090f1f0a0f170a17090b1f0d0d0a171f0f170d170b0a0d0f1717170d0f0f090f0d0a0d0b,
    0x011f170b]) (n := 45)
  decide +kernel

/-- 43 leaves below this path. -/
theorem tile0962 : Checked
    (route [11, 8, 7, 8, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x090a0d0f0f170f0a080d171709170a171f09170a0c0d0a09080c0f0f170c080f17170d080c170a0a,
    0x0f0f170c0c171f17170f090a0c171f0c0a0d09171f1f0f0a170f09170a080c170a0d171717170b17,
    0x010f0f1f0908]) (n := 45)
  decide +kernel

/-- 37 leaves below this path. -/
theorem tile0983 : Checked
    (route [2, 4, 1, 7, 8, 7, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0d0f17090f0f090e0d0f17080a0f0f0f0f0c090d172709170f090e0d0f0f08170e0f0b0a080c0e09,
    0x011717170f0f0f0f0c080e080f0a0c0e1717171f0c090e1f0a0f170d1717090d0f1f]) (n := 45)
  decide +kernel

/-- 57 leaves below this path. -/
theorem tile1004 : Checked
    (route [10, 5, 6, 4, 2, 6, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f170a0f0c0c0f0d170c09091f0f270c0f0f0a0f0c0c0b0f0d170c0f0f0c0f0f0a0c0f0d170c0909,
    0x17080c1f0d0b0f0f0b0c0f0f0f0f0f080a0c0c0f170f0f0a0f0c0b170c0b0c0f0d170c0f0f170c0c,
    0x011f170c0f170c1f1f17092717170d0a0c0b0c170f0c0f170b0f0c170f0d0a170c0b]) (n := 45)
  decide +kernel

/-- 18 leaves below this path. -/
theorem tile1044 : Checked
    (route [11, 5, 11, 6, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x013717271f080d1f1708091f17091f1709080b0c2f1f082f090b1f371f090c2717090b09]) (n := 45)
  decide +kernel

/-- 57 leaves below this path. -/
theorem tile1151 : Checked
    (route [4, 3, 1, 10, 12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0c0f0f08170c1f0d1717080f0f08091f0c080a0b171708270b1f0c0c1717170b080f0d170a0d0d0e,
    0x0f0f080c0f0f080f0f08091f0f0f08080c0b0d1f1f08170c0c0f0f081f0f0f08080c1f1709171f08,
    0x0117170f0c171717080f0d0d170c0b0e170c0f170f170f0a0d170c0b0e170c080f17]) (n := 45)
  decide +kernel

/-- 5 leaves below this path. -/
theorem tile1180 : Checked
    (route [4, 2, 3, 8, 6, 9, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0117275f170f0c0c0e0e]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
