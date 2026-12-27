import SPR.N8.Atlas566.Check13

/-!
# Kernel checks for 974 leaves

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

/-- 87 leaves below this path. -/
theorem tile0008 : Checked
    (route [8, 11, 1, 11, 3, 9, 6, 8, 0, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0d0f0a0f0d0f0d0d170f080f0c0b1f0f090f0c170b1f0f090f0c0f0b0f0a0f0d0f0d0d0f0b0c0a,
    0x0d170b0c0f170f0b0f0f0b170b090d0f0f080f0b0f0f0a0f0b090c1f0f0f0809170f09170b0c0f0a,
    0x090f0d0f0d0d0f0f0a0f0b170c0f0f0a0f0b090f0f0b0f0b170c170a0f0f090f0b0f0c090f0d0f0d,
    0x0b0c0d170b090f0f0c1f0b170b0f0f0c0f0f0a09170f0c0b170b0c170f0b170f0c0f0f0a0b0c270b,
    0x012f0f0f08170b0f0b0c0f17170f]) (n := 45)
  decide +kernel

/-- 43 leaves below this path. -/
theorem tile0243 : Checked
    (route [10, 5, 6, 13, 3, 4, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f0c0f0c08170c0b170d0a170f0c0f0f0c0f170a0c0f0c0b1f0f0f0c170f0c0a0b170c170d0a09,
    0x0f0f0c170f0c0c170f0f080c090f0f0c170f0c0a08170c0b170f0f0a0c170c0f0f08170c17170c09,
    0x010f1f0c1f0c]) (n := 45)
  decide +kernel

/-- 13 leaves below this path. -/
theorem tile0283 : Checked
    (route [11, 11, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f17170a1f1f0a0927170f0d0a271f1708170f0d0a0b090c0d]) (n := 45)
  decide +kernel

/-- 8 leaves below this path. -/
theorem tile0289 : Checked
    (route [11, 12, 7, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0117170f0f170f0d0d080c170a1f0d0d]) (n := 45)
  decide +kernel

/-- 71 leaves below this path. -/
theorem tile0544 : Checked
    (route [3, 2, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d081f0c0d080f1f0f0c0f0c08170d170d170a0d270b17170c0d0c0917170f0d170c0f0f0c0c0e0c,
    0x0f1f0f0b08090f0f0f09090f0a1f0d1f0d170a0d171727090d1f0c1f0a0d080f0f0f0f17170c0f0a,
    0x0f0f0f170d0d08170d170d0c1f0f0f0d0d170f0f081f170e090d0f0f0e0c0d0f0f0d170f0c0d0a0f,
    0x010f0f0d170f0c0d0f0f0d0a0f0f0f0d0d1f0f0c0d08]) (n := 45)
  decide +kernel

/-- 73 leaves below this path. -/
theorem tile0594 : Checked
    (route [10, 4, 1, 11, 9, 6, 7, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0e0e1f0c17171f090f0f0908170c0b0f1f0f0c170f0c090b090f0f09170f0c170f0c090b0a0d0d08,
    0x0f0c090f0a0917170f170c170a0b09170a0d0d0f0f0f09090f0a170d0f1f0b0f0d0c0d1f170f0c17,
    0x0f0d0d0f0f0d170c0d1f0f0c17170f0f080e170f08090d170f090c171709170c0a0b0d090f0f0f0f,
    0x010f0f0d0f0f0c0d17171f170f0c0e0b170a0d170f0c0c0d0f0f]) (n := 45)
  decide +kernel

/-- 4 leaves below this path. -/
theorem tile0604 : Checked
    (route [4, 9, 13, 7, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f090f0c0f0d]) (n := 45)
  decide +kernel

/-- 29 leaves below this path. -/
theorem tile0697 : Checked
    (route [2, 0, 8, 10, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170d170a170f0c0c080f0f0d170c0f0f0c0c170f0d170d170f0c0c08090e0f1f1f0f0f0c0c0e0e0a,
    0x01170f0c0f0c170d1f0f0c0f0f0c0c0f0f0d]) (n := 45)
  decide +kernel

/-- 34 leaves below this path. -/
theorem tile0798 : Checked
    (route [0, 10, 9, 4, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x17090a0b0f1f170c0b0c0d0f170f0f0c0c0e0c1f0f0c0f1f0f090b170c0d0f0f0f0f0c0c0e0c090e,
    0x01172f0f090d0f0c17170d0f0c170f0817091f170c170f0c0917170c]) (n := 45)
  decide +kernel

/-- 59 leaves below this path. -/
theorem tile0929 : Checked
    (route [1, 11, 0, 4, 8, 7, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0d170a0d170f170a091f1f0f0d090c171f0f0d090a0d1717170a091f170f0d170f0d0a090c0e080a,
    0x1f0f091f0b0a09171717080f0b17090a17090b0b0f0f0f0d0d0f1709171f0f0d090c0d0f170f0f09,
    0x01171f170f0f09170f09080b0c170f0f0817090a090b2717270a0c3717171f081f0e0a0c0817]) (n := 45)
  decide +kernel

/-- 57 leaves below this path. -/
theorem tile0977 : Checked
    (route [1, 6, 9, 4, 1, 0, 8, 7, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0a090f17090f170f090a0d0f0f170c0f090f0d0a0d080c170f170d170d1f090c0e0f1f17090a0b0b,
    0x0d080f170f170a080d17170a0f0e0d090b0a1f0f270d270d0a170f170d170f0e0f0b0d0a17171f0a,
    0x01172f17090a2f17090f0f0f090d17170a0f0e0d0f0f0f170c0d0d0f170f0d0c170e]) (n := 45)
  decide +kernel

/-- 63 leaves below this path. -/
theorem tile0984 : Checked
    (route [9, 4, 1, 7, 8, 7, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0f17090d17170e1f0f0e090d1717171709090d17170f0d0c0f0b1f0f0b091f0f090e0d080c0a0e09,
    0x17090f0f170a090c170f0f0909170b0f0f0d17170a0f0b090c080a1f17091f0b0f17091f17090d0f,
    0x090d0e0c0f17170a090f170a0f0a0f0f0f0c0d17170e0f170a270e090d0e0c080f17081709170b0f,
    0x010f0f0f0f1f]) (n := 45)
  decide +kernel

/-- 16 leaves below this path. -/
theorem tile0985 : Checked
    (route [11, 1, 7, 8, 7, 4, 11, 2]) := by
  apply checked (s := stream [
    0x010f170f0a080f0a0f17170c0a0f0a17171717090f0b0c0a170f170d0c0a0809]) (n := 45)
  decide +kernel

/-- 41 leaves below this path. -/
theorem tile1023 : Checked
    (route [13, 4, 8, 9, 6, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0c1f0f0c0b0b0f0c0b0f0f0c0f170c170c1f170c0b0b170c1f1f170c170f0c0b0b170c09091f0d0d,
    0x0f0f0c270b0b170f0f0c0a09170c17170c0f0c170f170c1f170d0b0e17170b0c170f0c0817170d17,
    0x010f]) (n := 45)
  decide +kernel

/-- 17 leaves below this path. -/
theorem tile1045 : Checked
    (route [12, 11, 6, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x011f17090f0f0f170f170c090d0d08170f0f0c0c0f0f0c0b17170c0f0f0c0b09080c]) (n := 45)
  decide +kernel

/-- 70 leaves below this path. -/
theorem tile1078 : Checked
    (route [11, 1, 6, 9, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170f0c170b08170d0c170d170f0c0d0b17170c0f0d0f0d37170f0c1f0b170d0c170d1f0d0b090a0d,
    0x0b0c170d270d0b0f0f0c171f0c0b1f0d1f0d090f0f0c171f0c0c170d170d17171f0c0e270b170d1f,
    0x0f0c09371f0f0f0c0b170c1f0f0c0b1f170c080a170f0c170b090b0c170f0f0c0c170d2f171f0c17,
    0x0117171f0c171f0e0b0b0f0f170c0b0917170c0f]) (n := 45)
  decide +kernel

/-- 5 leaves below this path. -/
theorem tile1097 : Checked
    (route [12, 3, 10, 0, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x010f170c1f1f17090c0c]) (n := 45)
  decide +kernel

/-- 24 leaves below this path. -/
theorem tile1111 : Checked
    (route [11, 8, 9, 4, 11, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x080b0f0f09090e1f0f092f2f2708171f082f17090b0e1f1f081f090b0c1f170b17091f0b090a0b0d,
    0x01171f0c270f1717]) (n := 45)
  decide +kernel

/-- 40 leaves below this path. -/
theorem tile1149 : Checked
    (route [8, 11, 12, 5, 13, 10, 3, 12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0b17170c170f0c09170d17170c0f0f0c09170f0c170d0b081f170c170d170f0c170d0b0b0c0e080a,
    0x0117171f0c0a170b47081f1f17170c170f0c0b080c270d1f0f0f0b0c1f0f090b171f0f09170d0a2f]) (n := 45)
  decide +kernel

/-- 64 leaves below this path. -/
theorem tile1179 : Checked
    (route [8, 11, 1, 6, 9, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0c17090b172717090e1f0c17170c0b1f0d0c1f1f1f0d0d2717090b1f27270c0e2f0b270d0c080a0b,
    0x0d0c0f170c170d170f0c0d370f0d170a0f0d0f0d0c0b0d082f3f1f0d0c271717170c0d0d1717170d,
    0x0f0c0c0c0f0f0f0b0a0f0f0a1f170c0b0d17170d0c0d0f0f0c0f1f170f0c0c0b0c17170d0f0f0c0f,
    0x010f0f0c0f0f0c17]) (n := 45)
  decide +kernel

/-- 51 leaves below this path. -/
theorem tile1195 : Checked
    (route [7, 13, 5, 11, 1, 6, 2, 7, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0b08170f09170b0c0f0f081709170f0c1f0b1f170b090b090d0a0f0f0b1f0f091717090f0c0a0d0c,
    0x0d0b0f0f080f0c27170c0b091717170b170c0d0f170b090f170b0c0f0f090f0b0f170b09170f092f,
    0x01171f170f081f09170c0d0b1f271709170c1f170c0b]) (n := 45)
  decide +kernel

/-- 24 leaves below this path. -/
theorem tile1204 : Checked
    (route [4, 1, 6, 9, 7, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x3f0f0f0c0c0f170d2f0f0c0f0f0c0c0e1f0f0f0c0c0b0a17170b0f0c0f0f0c0c1f0f0f0c0c0b090e,
    0x01171717090d0f0c]) (n := 45)
  decide +kernel

/-- 49 leaves below this path. -/
theorem tile1292 : Checked
    (route [13, 8, 6, 2, 0, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x170b170b09080d0f171f080d0c0f0f0f08171708080d170c0a0908170f0f08171708080d0c0d170c,
    0x0c1f0f1709171f09080d0f17080c0f17080f0c0a09170f1708080f0a0f0c1f0f0c1f3709170f0c0f,
    0x010f170d0f0c17170c0f0f0c0f0c0d081f0f]) (n := 45)
  decide +kernel

/-- 32 leaves below this path. -/
theorem tile1329 : Checked
    (route [9, 6, 4, 8, 0, 2, 4, 0, 8, 11, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0a1f171f1f090f17090e0d0c0e081737171f0f090c0e0a1f1f1717090c17170f09270e0c0e0a0809,
    0x010f0f09170f17091f170e0e0d0c27270f0f0f081f090d0c]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
