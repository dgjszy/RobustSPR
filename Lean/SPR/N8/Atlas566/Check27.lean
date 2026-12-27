import SPR.N8.Atlas566.Check20

/-!
# Kernel checks for 983 leaves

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

/-- 55 leaves below this path. -/
theorem tile0065 : Checked
    (route [4, 10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f170f17170b080e0f0a0d170c170d170f0b1717170a0f0c0b0f170b090e170c082f0b090f0d170c,
    0x0f0a1f170f0d0a170c0b0f0f0a0f0c09171708270a170c17170b270a170c090b170c1f0f0c0b0e08,
    0x010f0f0f0f0d0d170b08170c170a0f0d170f170a170c1f0b0e0f0c0f0b0f]) (n := 45)
  decide +kernel

/-- 2 leaves below this path. -/
theorem tile0066 : Checked
    (route [5, 11, 10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01270f0c]) (n := 45)
  decide +kernel

/-- 85 leaves below this path. -/
theorem tile0101 : Checked
    (route [0, 11, 13, 8, 10, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c1f170c0f0f0c0f0d0a090b170f0c0f0f0a0f090f0c170f0d0f0c0a0f0f0a0f0c090b0c0f0d0d09,
    0x0c0f0d0d0b0e0f0f090f0f0a17090c1f0f0c0f0f0c090c0f0f090f0f091f0a1f1709170f090f0d0a,
    0x0a09171f0a170f0f090f0f0d0a0b090c0c1f17090f0f0a17170b0f0c090b0f0f090f0d0a170c1708,
    0x0c170d171f0c0f0d0a0b1717170c17170f0d0c0a0b0f0f1f0a0c170f0c0c0f0f0f090c0f0f090f17,
    0x01170f0a0f0f090f0f09]) (n := 45)
  decide +kernel

/-- 68 leaves below this path. -/
theorem tile0220 : Checked
    (route [8, 9, 4, 12, 0, 11, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0e170c170b0b0d0f170f0f080c1f0b0d0f170c171709170b171709170b170e0c17170c0b0d0c0e,
    0x0c0f0d0a0d1f0b0c0f0f0817080f0f0f0c0a090f170f08170c0e0c171717080a170c0b080e171717,
    0x1f0b0d170c170f0b080f1f17090f0f0f09080f0d0a17170c17170c090b0d0f170c0f0f08170c170f,
    0x010f0f0f0f09080817170f170a1f090e]) (n := 45)
  decide +kernel

/-- 34 leaves below this path. -/
theorem tile0275 : Checked
    (route [13, 13, 3, 4, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c0f0f09090f0c0f0d0a17170f0b0f0f0a090e170c0f0f0908170f090f080f0c0f0d0a170c0b0d,
    0x01170f17080f0c0f0f0f08080f0c0a0d0f0f090f0c0f0f0c09170c17]) (n := 45)
  decide +kernel

/-- 74 leaves below this path. -/
theorem tile0297 : Checked
    (route [6, 0, 2, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170f0c0b090c2f170c170f0c0b0b090d171709170b17170c170e170b27170c170b090d170c170b0c,
    0x0c170f0f0c0f0d0d17170c0b170f0f080c17170c0b090f0f0c17170c0f0d0d17170c0b170f0b170c,
    0x0f170c0917170c170e0b0f0d0d17170c170e0b1f170c1f170c1f170c090f0d0d17170c170e0b1f0b,
    0x010f27170f0c0f0b0c0d1f170f0c0f0b0c0917170c0f0f0c0b17170c]) (n := 45)
  decide +kernel

/-- 15 leaves below this path. -/
theorem tile0383 : Checked
    (route [12, 11, 6, 12, 4, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f1f0f0f08090f0f170f0f0f080a080d080f0f0f080f170c0a0b090c0d]) (n := 45)
  decide +kernel

/-- 46 leaves below this path. -/
theorem tile0401 : Checked
    (route [1, 4, 6, 5, 11, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f080f0d0d17270f0d0d170e0c090b1f0f17080c0f17081f0c0b171f0c0f17081f0c0b090f0d0a0b,
    0x0d0a0f1708171717080f0d0d0c0f0f08170f17080f0d0d0c091f1f0c1717081f0f0e0c0f0d0d170f,
    0x01171717080c0f17081f090f]) (n := 45)
  decide +kernel

/-- 35 leaves below this path. -/
theorem tile0436 : Checked
    (route [10, 6, 1, 9, 2, 3, 8, 10, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0f0f1f0f0a0d0e0f0c0b17171f0a0b091f0c1f0f0f0a0f09170c0b170c080c170f0c0d0f0f0c0c,
    0x010f1f170d0f0a0d0f170c2717170f0d0a0c0b081f1717170d0a0c09170f]) (n := 45)
  decide +kernel

/-- 49 leaves below this path. -/
theorem tile0447 : Checked
    (route [0, 2, 10, 11, 6, 8, 9, 3, 8, 10, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0e170c0a0b0f0f0a170b0c170f0c170f0f0b0f0c0a0b0f0f0b0c090c0f170c170d1f0a170f0d0c0d,
    0x0d17170f0d0c080b0a17171f0c0a090c0f0f0c170f0c0a170f0b170c170f17170b0f0d0d170f0d08,
    0x010f1f0f090a17170b0f170c0f171f090f0d]) (n := 45)
  decide +kernel

/-- 6 leaves below this path. -/
theorem tile0699 : Checked
    (route [13, 9, 0, 8, 10, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x011f1f0c170f08170a0d170c]) (n := 45)
  decide +kernel

/-- 55 leaves below this path. -/
theorem tile0763 : Checked
    (route [11, 11, 9, 8, 7, 13, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f0817090f0b080f0f08171708080a0f170a0f0f0a091f0f0f090a080f1f0f090a0b090e0c0d0e,
    0x090c0d27170f09092f171f1f0d0a0c0f1717170d0c0f0b0a090e171f08171f0a170b091f17090f0b,
    0x01170f170d0f0b090f170a1f0c0d17170f0c0d0f1f0d0f0f170c0a090f0f]) (n := 45)
  decide +kernel

/-- 23 leaves below this path. -/
theorem tile0785 : Checked
    (route [4, 7, 10, 9, 1, 6, 2, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x1f1f0c170c170f0c0f0f0c1f170f0c0f0f0c090b170f0c0a0d170f0c0c0b0917270f0f0c0c0e0c0e,
    0x010f170b0f0c]) (n := 45)
  decide +kernel

/-- 22 leaves below this path. -/
theorem tile0865 : Checked
    (route [8, 4, 7, 8, 2, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x171f080c0d090f0a0f0f170c0d17170f0f080c0f0a0d0f0f0d17170e1f0c0d0f170d0a0809170a08,
    0x01171717]) (n := 45)
  decide +kernel

/-- 11 leaves below this path. -/
theorem tile0882 : Checked
    (route [12, 9, 4, 7, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x011717170c0f0f0f0c0b090d1f171f0c0f270b090d0c]) (n := 45)
  decide +kernel

/-- 28 leaves below this path. -/
theorem tile0916 : Checked
    (route [1, 3, 4, 1, 7, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0d0d0f170f0f0a0d0d170f0d0d080a170f171f080d170d0a090c17170f1708170d0a170b0c17090b,
    0x010f1f0f0d0a170927170b0f170d170f]) (n := 45)
  decide +kernel

/-- 60 leaves below this path. -/
theorem tile0921 : Checked
    (route [0, 8, 10, 4, 1, 7, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0c0e170f0e0f170c0d080f0f080f090f0e0d0d0f1727170a0d0d1f0f0a0f0f0c0d170d0d090c0a0b,
    0x091f0f090f1708170d1f0f170d170d0c0a0b171f0f0d0a090f1f0f1f08170a0d0d170f0f0c0d0f17,
    0x010f0f090f0f0f090a1f090a1f1f0b0f1f170d0c1717170d17170d080c172f0a090b0a17171f0b0a]) (n := 45)
  decide +kernel

/-- 75 leaves below this path. -/
theorem tile0975 : Checked
    (route [0, 2, 4, 1, 0, 8, 7, 4, 11, 2]) := by
  apply checked (s := stream [
    0x170f0d171717090d0c0d0f171f170d0c0f0d0c0d0e0f17170c0d170f0f0c0b0e1f0a0f170e0b0a09,
    0x0d0f0f0c0a081f0f0f0c0d0f1f0c0d090b1f0f0f0c0d0f170f0d0c0d170b170f170c0d0a0b0f170d,
    0x0e1717080a0d0c0e0f17080f0b0a1f170a0f0f0a090f0f0c0f0f0f090c0d0f0f0c0a0f0f090f170c,
    0x010f170d0f1f0d0c0f0f0c0a170f0f090d0f170d0f0f080f170c09171f09]) (n := 45)
  decide +kernel

/-- 10 leaves below this path. -/
theorem tile1082 : Checked
    (route [4, 12, 8, 6, 9, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x010f170b0f0c17170f0f0809170c0e081f0b0f0c]) (n := 45)
  decide +kernel

/-- 50 leaves below this path. -/
theorem tile1084 : Checked
    (route [3, 7, 11, 12, 8, 6, 9, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x17170c0b0a1f0c0e090c0f2717090a171f170c0e0f0c0c17170f0c0c171f0c090b1f1f0f0c0c090b,
    0x0c090f27170c0e0f0c0f0f0c171f17090a1717080c0d270c1727170c0a170c0b0e1f0f0c171f170c,
    0x011f271f171717081f090e2717090b0d0c0a1f2f]) (n := 45)
  decide +kernel

/-- 63 leaves below this path. -/
theorem tile1107 : Checked
    (route [0, 5, 4, 8, 9, 4, 11, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x17170d27091f170d0817170817090b0b0f2f0e17170c171708170c0d0e2f1f170d17090e0b090b0a,
    0x170c0f090b0e0b09171f17170c17170f0817090d170c0d0e0b17170c170d171f1f0b0d1f08170c0d,
    0x0f0c27170c0d0e1f1f17170c0d0e1717170d0e17090b17171f0c17090e090b0b0f170c1f17170c17,
    0x010f170c1f17]) (n := 45)
  decide +kernel

/-- 33 leaves below this path. -/
theorem tile1212 : Checked
    (route [8, 2, 7, 11, 8, 6, 9, 7, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170b091f170c1f1f0b09080e1727091f17091f0b080c0d0d0f170d170d0f171f170e0e0d1f0c0d0c,
    0x0117170f0c0d170f0f0c0e170c1f27092717170b0908170f0c27]) (n := 45)
  decide +kernel

/-- 35 leaves below this path. -/
theorem tile1214 : Checked
    (route [13, 9, 7, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170c0b0f0f081709170c170f090f0c0b0d08170c1f17091f170c0c1f1f0f0c0b0f1f0b090d270c09,
    0x01170f09170c0f0f090d17170f0f080f0c0d27090e170c0d17170c1f1709]) (n := 45)
  decide +kernel

/-- 49 leaves below this path. -/
theorem tile1293 : Checked
    (route [13, 2, 0, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0d171f0d170c0f0f0d0d2717170b17091f0f0f08170f0b090f0f080c0d0a0e0f0f080c0d08091f0c,
    0x080d0e0f0c0d0f0f0c0f0d170d17170f1717080e170c0d17170f090f0c0b170f0c0b090e0f0f080c,
    0x01170f0d0f170f0f0f08090f1f0f0c0f0a09]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
