import SPR.N8.Atlas566.Check09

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

/-- 10 leaves below this path. -/
theorem tile0002 : Checked
    (route [4, 2, 6, 8, 0, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f090f090f0c0f0f0a09170b0f0c0f0b0f0d]) (n := 45)
  decide +kernel

/-- 12 leaves below this path. -/
theorem tile0045 : Checked
    (route [7, 8, 11, 12, 11, 6, 3, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f170c080f0b0f170d0f170c1f0d0c1f0a0f0d0f0a0d]) (n := 45)
  decide +kernel

/-- 2 leaves below this path. -/
theorem tile0047 : Checked
    (route [4, 6, 3, 1, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01170f0c]) (n := 45)
  decide +kernel

/-- 35 leaves below this path. -/
theorem tile0087 : Checked
    (route [0, 1, 2, 11, 13, 8, 3, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c171717090c0f0f0c0f0b170f0c0f0b0c0f0f0a0f0c0f0b090c0f0d0d0f1f0f0d0d0f090f0c0c0e,
    0x011f170f0c0a170f0c1f0f0c0f0d0a0f0d0f0d0d0f0c1f0f0f0a0f09170b]) (n := 45)
  decide +kernel

/-- 82 leaves below this path. -/
theorem tile0156 : Checked
    (route [10, 11, 12, 10, 1, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0b170f0f0b170d0a090d0c0e171f0f0b0f0f0f080a170b0f170f0d0a1f0b0c0d170f0b080a090c,
    0x0d17170f0c17170b170f0d170c0f0f0c0f0c0b0e0d0a08171f0f0b1f090d170f0b1f0f0f080c1717,
    0x0f0b0f090f0c0b1f0f0f0f0d0a0c170f0d09170f17080f0d0a0b1717080f0f0a09170c270b0c0e0a,
    0x171717170d170f0b08170f0b0e0d0a0c170f0b090f0f17090d0f1f0c0f0b17170f0d0a170c0f0f0a,
    0x01170f0b]) (n := 45)
  decide +kernel

/-- 53 leaves below this path. -/
theorem tile0320 : Checked
    (route [11, 12, 10, 11, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0d0a1f0e0c0b2717090f170f0d0a1f081f1708090c1f0f0f270f0b0a0f0b17090a0c170e0b090d,
    0x0f0d090d271f08081f17090e0c0f17170f080f0b0a1f090a170f09171708170b171708170f080917,
    0x010f0f171f080d08171f1f1f08171708090d0a170f170d170d1f]) (n := 45)
  decide +kernel

/-- 9 leaves below this path. -/
theorem tile0367 : Checked
    (route [10, 1, 7, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f170d1f0c17170f0d0f0f0c0f0d0c0b0c]) (n := 45)
  decide +kernel

/-- 58 leaves below this path. -/
theorem tile0408 : Checked
    (route [10, 13, 5, 11, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x090b0c080e0f0d0a1f0f0f0a1709171709080c0f0f0c27170f1f0f0a0d0f170c080b0c0e0f0d0a09,
    0x170c0a170f0d090c080b1f17170c0f0f0c080b170f0f0f0d0d0c1f17090f0f080f0f08170c0f0f0c,
    0x01171717080c170f0a17090f0f080f170c0f0f080f0d0a0e170f0f0c0a090c1717091f0f]) (n := 45)
  decide +kernel

/-- 32 leaves below this path. -/
theorem tile0505 : Checked
    (route [11, 9, 11, 3, 6, 7, 1, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0d0f170c170f0b170c0a17270c0b17170f0b0c0e0d170f0b270f1f170f0b0b0d1f0f0b0d0c0a09,
    0x0117170b0f170f0b0a1f0f170d0f0d0a171f0f0d0f0d0a0b]) (n := 45)
  decide +kernel

/-- 77 leaves below this path. -/
theorem tile0611 : Checked
    (route [11, 6, 1, 10, 3, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x090f0f0c090f0f090c170f0c0a0a1f0f17091f1f0c0d0a1f170c0f170c170b0f17090a0d0c090c0e,
    0x17170c0e090c0f0f090a0a0d1727170f0e0a0c0f0f0f1f090a0c091f170f0f0c1f090d17080c0f0f,
    0x0d170f0f0a0f0c0d090c270f0f0c0f170c0e17080f170c091f0b0c0f0f0f0a17090c0f0f090f0c17,
    0x01171f0f0a0a0f0f0c0f0f0f090c0e0d170f1f170c0e0f0f170e0c0d0a0917170f0c]) (n := 45)
  decide +kernel

/-- 68 leaves below this path. -/
theorem tile0656 : Checked
    (route [5, 3, 7, 13, 8, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x080a0f170f0c0917080a0f17170c0a0f0f0a17090a171f1f090a0b09170f170f0b090f08090a0e0c,
    0x0f0c170817170e170f0f0c0917080c090f0a0a0e1f170a0f170a0f0f090b090f1f090a1717170c1f,
    0x0f170d0c0a09171f0f1f0a0e0f0f0b0f0b090a2717170f0a09170f0a081f170f090a270b090a0c0f,
    0x010f0f0f0c0a170a0f17170f0b0c0a0f]) (n := 45)
  decide +kernel

/-- 75 leaves below this path. -/
theorem tile0658 : Checked
    (route [2, 10, 7, 13, 8, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x1709170c170f170b0c17170c09170f090c0f0f0d1f0c0f0c0a0e0d1717170f090e0f0a170c0d0a09,
    0x170c17170f0c1f0a0e170c090d080f17171f090e0f0a0d170c0a17171f0a0e170c170f0a0d170c1f,
    0x0c0a0f0f080c0f170e171f0e0c170f0c0a170f0a0c090d0e17270d0f0c1717170d170c0f0f0c0a0e,
    0x011f1717091f0c0d17171f090f0c0d0f0c170f170c0e0f0f17090b0c170f]) (n := 45)
  decide +kernel

/-- 22 leaves below this path. -/
theorem tile0679 : Checked
    (route [4, 6, 8, 0, 9, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x09170a0d170c1f17090f0c0f170d170a0d171f0c0c1f0f0c1f170c170f090a0d1f0f0f0c0c0c0b0e,
    0x0127170f]) (n := 45)
  decide +kernel

/-- 45 leaves below this path. -/
theorem tile0688 : Checked
    (route [6, 3, 4, 11, 6, 8, 7, 9, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0e1717170c0b0c0d080a2f170f170c0d0f0f0d170d080a171f170d0a1f170b1f170917080a0d0c09,
    0x0b080a0c0f0f091f0f170c0b170e0d0f170a170f0f0c170e0b17170e0a0d0c0f170f0c0d0f170b17,
    0x01271f17170c170b1f0f]) (n := 45)
  decide +kernel

/-- 68 leaves below this path. -/
theorem tile0747 : Checked
    (route [1, 2, 7, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x080c0a0f0f0f0d0c0f0d0f17091717090c0f0f0817091f0f0f080c0b080f0f0817170c080a0c0e0d,
    0x17170a1f0c0f0b0c1f0f1f0a0c170b0f170a1f0c0f0b0c080b0f1f0c170f0f0e0c08170f0c170f0c,
    0x0f080c0f170c090f0f090f0f080f090c08170f0c17090f0f090f09080c0f0f09170f0f080a0c170b,
    0x010f0f1717170c080d0f2f0d0c0d170f]) (n := 45)
  decide +kernel

/-- 37 leaves below this path. -/
theorem tile0767 : Checked
    (route [6, 5, 4, 11, 11, 9, 1, 6, 0, 8, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x080f1f080c0f0f0c0a1f1f170c170f0c090b1f17091f17090f0b0c0b170f0f08080f17080c0a0908,
    0x0117170c170a0f170817170b09170f1709171709080d0c0f0f08170c0a09170f0f0c]) (n := 45)
  decide +kernel

/-- 60 leaves below this path. -/
theorem tile0771 : Checked
    (route [13, 11, 11, 11, 9, 1, 6, 0, 8, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170b0e0d080c0f1f0d170f1708090c0f170d170f1708090c0f170d0f170f0f08090d0c0e080a090d,
    0x170f0b17090f0b08170f09170f0f0a080f0b0f0f0f080a090d170f09170f0b17090f0b0f0f080f09,
    0x010f0f170d0d17170f0f0c080f0a0c17170e0f0f0f0f0809171f0f0a09080d0c17170c0a08170f09]) (n := 45)
  decide +kernel

/-- 66 leaves below this path. -/
theorem tile0789 : Checked
    (route [0, 2, 4, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x1f1f0b0f0f090c1f1f0b080917170f0c090c0a0d0b17170b0f0c0f1f1f0f0c0b0d170f0c0c0e0c0e,
    0x09171709170c170c170f0e0f0f090c0f0f09170c081f170c270b091f170c171f0b090c0f0f0e170c,
    0x170c0b0d0f0c170f090f0c1f0f0f0e170c2709170f0c17090a0d1f170a0c0b170f0a27170a170c0b,
    0x011f270f09170f1709170a0e]) (n := 45)
  decide +kernel

/-- 33 leaves below this path. -/
theorem tile0878 : Checked
    (route [0, 8, 4, 5, 9, 4, 7, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0d090a0b271f0c171f0d0d370e2f1717170e170c0d0d2717090b091f0f0d170d1f170d2f0d090a0b,
    0x010f0f1f0c17170c1f0f0e170c0f170a170c090d0b17170d170f]) (n := 45)
  decide +kernel

/-- 39 leaves below this path. -/
theorem tile0919 : Checked
    (route [7, 10, 8, 3, 4, 1, 7, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0d0d0f170d1f0f0d0d0b09170f170d0c27170f0f0c0d0a0817170d17170d080f17170d0a0b090e0c,
    0x0117170d0f170d1f0d080f1f0d170d091717170a0d2717170d0c170d0d0f17170a0d0f1f0c0f]) (n := 45)
  decide +kernel

/-- 45 leaves below this path. -/
theorem tile0973 : Checked
    (route [9, 3, 10, 8, 1, 7, 4, 11, 2]) := by
  apply checked (s := stream [
    0x170a0e170d0d270f0f0d170f0b081f090f170f0e0c0d0a0b080a1717171f0d0e171f270d0a0b0a09,
    0x170d27090e0f0f0e0f0b1f0f0f0b080f0f08170b0e0a1f17170d270e0a090b170f170d17090a1f0f,
    0x011f1f08170b270f170a]) (n := 45)
  decide +kernel

/-- 14 leaves below this path. -/
theorem tile1063 : Checked
    (route [12, 0, 6, 4, 3, 10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0117170c1f170c0f0f08170c0a0b0f0f0a0c17170f0c17080b170c09]) (n := 45)
  decide +kernel

/-- 20 leaves below this path. -/
theorem tile1233 : Checked
    (route [1, 11, 0, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0127271f1f0f091f170817270a0b37090c0d0a0f0f0f080f090b1717271709270b0c0a1f090b0e0a]) (n := 45)
  decide +kernel

/-- 21 leaves below this path. -/
theorem tile1281 : Checked
    (route [13, 0, 2, 8, 7, 1, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x17090f0f080c0f170d0f171f0f0f09080e0a0f0f080c0d1717090f0f080c170f170c0d0b090e1f0c,
    0x0117]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
