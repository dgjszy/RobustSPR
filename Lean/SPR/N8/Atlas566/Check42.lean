import SPR.N8.Atlas566.Check35

/-!
# Kernel checks for 971 leaves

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

/-- 6 leaves below this path. -/
theorem tile0015 : Checked
    (route [10, 8, 11, 1, 10, 9, 6, 8, 0, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0117170a170917170a17090c]) (n := 45)
  decide +kernel

/-- 53 leaves below this path. -/
theorem tile0050 : Checked
    (route [4, 3, 11, 12, 11, 6, 3, 1, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f170d171f0c0f17170908170f080c0b170d0f0a0d1f0f170a0f0c0b170f0a170f0d170c0b0a0809,
    0x0f0c0f0f0c170f0d0a0f0f080f0c0917170a0c0d0b17170f0c08170f0c0f0d0f0a0f0d0f0a0d0a08,
    0x01170f170f17170b0c0f0a0d080f0d0f0a0d170f0d0f170a0c0f]) (n := 45)
  decide +kernel

/-- 86 leaves below this path. -/
theorem tile0133 : Checked
    (route [11, 6, 3, 8, 5, 10, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0f0f0c0f0d0a0c090b0c0f0d0c0f0f0c170d17170c170c170d0c0f0f0c0f170c170c0c170d0908,
    0x0f0a0d0f170c0f0d0a17170b170c1f0e170f0c0f0d0a0c0f170c17170c0b0f0f0c0f0d0a170f0b17,
    0x0b0f0f090f0f080f0d0a17170d0f0f0c0f0d0a0c0f0f0f0d0a1f170f0d0a0c090f0f0c0f0f0c0f0d,
    0x08170c0d0f0f0f080f090c0f0f0d0f0f0909170f0f0c0b0f0f080f0d0a170f090f0f090f0d0a090c,
    0x010f0f090f0f0f090c0c0f0f]) (n := 45)
  decide +kernel

/-- 84 leaves below this path. -/
theorem tile0217 : Checked
    (route [13, 5, 10, 2, 4, 12, 0, 11, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0a0d08090f0f0c170d1f170c170b170c080f1708170c17170c170a0f0d0f0d0f0a0d1f0c090b0e,
    0x0d0f0d0f0a0f0d0f0a0d0f0f080f0f080a170c0f0f080f0f080a170c09170f090f0d170c0f0a0f0d,
    0x0f0a080d170f080c170f0c170c0f0d0f0a0f0d0f0a0d080f0f0f0f0a080f1f080c0d1f0f0c170a0f,
    0x0a08170f080b0f0f080f0f090f0b0f0a0d0f0f0908170c170f080b090f0f170c0d270d170f0f0c0f,
    0x010f0f0c170d1717]) (n := 45)
  decide +kernel

/-- 2 leaves below this path. -/
theorem tile0235 : Checked
    (route [5, 11, 4, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f09]) (n := 45)
  decide +kernel

/-- 59 leaves below this path. -/
theorem tile0318 : Checked
    (route [8, 7, 13, 5, 4, 12, 10, 11, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0c080d17170f0908170d1f0a0f0d0d0a17170f2717090a080d27170a17170a170d09170d0d0b0b,
    0x1709170d1f371f090c08170f1f080f0d0f0a080f0d0a170d0d0a0f17270c0a1709171717170f1f08,
    0x0127170f091f080c17171f0f0b0c0a1f090b17171f0f0f0c17090f170c0f0f08090b0c080d17]) (n := 45)
  decide +kernel

/-- 6 leaves below this path. -/
theorem tile0342 : Checked
    (route [3, 2, 12, 4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f1f170e0e1f0c170b170c]) (n := 45)
  decide +kernel

/-- 55 leaves below this path. -/
theorem tile0398 : Checked
    (route [10, 6, 5, 13, 4, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f0c170c170f08170c0f0f080f0c08170c0b17170c0f0c17170f0c0f170a080e170c0b0f0d0a09,
    0x08170c170f0c090e170c080b0f0f0f080f0a0d170f0c081f0c0f1f0d0f1f170c0e08170c0b0f0d0a,
    0x010f0f0c1f09170c0f0f0c17090f0c08171708170c1f170c09170c170f0f]) (n := 45)
  decide +kernel

/-- 51 leaves below this path. -/
theorem tile0499 : Checked
    (route [10, 0, 1, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c170f0d0f0f0c0f0d0c0f0f0f0c0c170d0a0b090a170f0f080a0f170a09170c170d0f0f090c0c0e,
    0x0c17170c0f0a0f0d0d0c0b0f0f0c171f0a1f170c0c0b090f0f0c1f0f0f0c0c0c170f0d0f0c0d0f17,
    0x01171709170c17170c170c0a17170c1f17170d0a1717]) (n := 45)
  decide +kernel

/-- 64 leaves below this path. -/
theorem tile0526 : Checked
    (route [12, 8, 11, 3, 9, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0a09170d0b080b1f17170f0d0b0c171717080c091f170d170f0f0f0908170d0a170d0c0b0e0d0c,
    0x1f0c08170d0a1717170a0d1f0d1717170d0a170d0f17170d0a170d090f0f0d0f170f0d0a0c0f1f0f,
    0x170f0d080a1f170f0f170d0a08170d0a17270c0e0b0d0f0f0f17170b080d08171f0c17170c08170f,
    0x012717170b0f0f0d]) (n := 45)
  decide +kernel

/-- 35 leaves below this path. -/
theorem tile0541 : Checked
    (route [2, 11, 13, 7, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0d170f0c171f170c0d170a1f0c1717090f0a170c080e170c1f170f091708170a170c0e0f0c090d,
    0x0117170f0c0c170f0f09170d170a0d17171f080d170c0c0b1f1709170c0f]) (n := 45)
  decide +kernel

/-- 35 leaves below this path. -/
theorem tile0661 : Checked
    (route [2, 8, 3, 2, 3, 1, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x09270a17170f0f0c0c0e0c0f17170c0d0f0a17270c1f0b170f0d0a1f0c09270d1f0d0f170c0c080e,
    0x010f0f090f0a170c0f0c0f0d0f0d0f0c170f0d170c0f170d170c0f0d1f0d]) (n := 45)
  decide +kernel

/-- 57 leaves below this path. -/
theorem tile0690 : Checked
    (route [10, 4, 11, 6, 8, 7, 9, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0e0c0d0917170c1f0f0f0c170c0e0d0f170d0f170f0c0e0d080f170d0f0f0c0d1727170c0e0d090a,
    0x0d170f0a0f0c1f17170b0c0e0d080f1f0f0f0f09080a0d0f0f0a171f0c0e0d17170a1f0e1717170b,
    0x010f0f0a17170c0d17170a170c170f0b170f0f090b0c0e0d0f0f0f090d0f0f170c0e]) (n := 45)
  decide +kernel

/-- 67 leaves below this path. -/
theorem tile0844 : Checked
    (route [10, 12, 8, 4, 1, 2, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0c0f0f0d0a0b081f0d0a080f1717170f0b0b0a0c0f1f0917170f170b170f0d0a0b0c081f0d0a090b,
    0x0d0a080f170b17170f0d0a1f170f0d0f1f0a08170f0b090a0b0c0f0f170f0a090817170a0f171709,
    0x0a17170f090f0a0c0f0a0d170f170f0a0d0c0f170b0f090f17090f0f090f0d170a0d0c0b0f0f0d0f,
    0x01171f17170d0a0b0f170a09170f]) (n := 45)
  decide +kernel

/-- 28 leaves below this path. -/
theorem tile0846 : Checked
    (route [0, 2, 0, 0, 8, 2, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0a0f090c091f0f170c1f0a0b271f0a09170f0f0c0f0a0c0f0f0a1f09170f0a0f0b0c0f0b090b0c09,
    0x012f370c1f0f0f090c17170c0b0f0f17]) (n := 45)
  decide +kernel

/-- 79 leaves below this path. -/
theorem tile0963 : Checked
    (route [3, 2, 1, 1, 7, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0e0a0c0b091f170f170d0c17170a090f0f090f0f090f0f090d0c0b170f0f0a0f090c1f0d0e0c0d0a,
    0x0a0e0c0b0817170d0f0f0d0b1f17170e0f0d0a17171f0e0f0f0c0d0a0b0c0f0f090f0f0f0f090f0e,
    0x09170b171f1f0d0c0a0c0e17170b0f0d170f0a170f0e0917170f090e0b17170f0a0c0d0c170f0f0f,
    0x011f170f170d170b1f0e0a0c27091f0b17170b1f0d371f0a0c0f0f09170c0b170f0a17170a1f]) (n := 45)
  decide +kernel

/-- 39 leaves below this path. -/
theorem tile1076 : Checked
    (route [13, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f0f090f0a0f0d17170f0b090f0c0d0d2717090f0f090c271f09171f090f0d0a0f0d1f0d0d081f0c,
    0x011f1709170c1f1709092727170f170d1f0b170c0e1f170c090d0a170c171f17090a170c090b]) (n := 45)
  decide +kernel

/-- 41 leaves below this path. -/
theorem tile1100 : Checked
    (route [12, 2, 3, 4, 7, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0b1f17091f17090b081f1f1708270b37090a0b17270c0e2f1f081f170827090b3717090b090c0e0d,
    0x0f27080d171708171f17080a0c2717090b17170c1f0b09172f0c1f17090b3f09171f0c1f09371f09,
    0x010f]) (n := 45)
  decide +kernel

/-- 12 leaves below this path. -/
theorem tile1126 : Checked
    (route [3, 6, 4, 8, 11, 3, 2, 1, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x012f271709170b17270a0f0b081717170d17090c0e1f090c]) (n := 45)
  decide +kernel

/-- 40 leaves below this path. -/
theorem tile1130 : Checked
    (route [0, 1, 10, 2, 1, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0d0f0d0d0c0a1f1f0f0d17170f0d0a0b0c090b0f0f09171f0f0a0d0f0f0b09170c0b1f0c170c0c0e,
    0x0117171f0a0b1f0f0d0c170c1f1f0c0f170c09171f170f0d0b0c171f0b17170c1f0f0f0a0c0f0d0f]) (n := 45)
  decide +kernel

/-- 16 leaves below this path. -/
theorem tile1221 : Checked
    (route [6, 11, 5, 0, 6, 8, 2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x010f271f0a0b171f080b0f0f0b0e17270c170e0f0f092708170e170f090b0b09]) (n := 45)
  decide +kernel

/-- 8 leaves below this path. -/
theorem tile1250 : Checked
    (route [13, 9, 8, 4, 7, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x011717170817090a2f271f082f090a0d]) (n := 45)
  decide +kernel

/-- 30 leaves below this path. -/
theorem tile1284 : Checked
    (route [4, 1, 6, 2, 0, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0d0f0c17170c170c1717170b091717090c0f0f080f0f0b090f17090c080d0f0f080f0f080c0c0e0e,
    0x010f1f0d1f0f0c170f170b09170c171f09170c08]) (n := 45)
  decide +kernel

/-- 18 leaves below this path. -/
theorem tile1327 : Checked
    (route [11, 1, 0, 2, 4, 0, 8, 11, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0117170e17171f080a172f0a0927170927171717080f1f080e0d0a0f1f1f0e0a090c0e0a]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
