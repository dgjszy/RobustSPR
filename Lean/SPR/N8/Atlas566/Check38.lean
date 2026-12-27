import SPR.N8.Atlas566.Check31

/-!
# Kernel checks for 952 leaves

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

/-- 39 leaves below this path. -/
theorem tile0022 : Checked
    (route [10, 4, 7, 8, 11, 8, 10, 9, 6, 8, 0, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0f0f09080f0d0a170f0c0f0f080f0c0a0f0f090f0f0a170c0b090f0d0f170f0d0d0f0f090a080c,
    0x011f0f0917170f0c0c0f0f0f080c09271f090f0a0f0d0f0a0f0d0d0b0f0f0f0f0c0817170c09]) (n := 45)
  decide +kernel

/-- 33 leaves below this path. -/
theorem tile0062 : Checked
    (route [10, 6, 8, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0c0f170f0c080f0d0a17170c0f0f0c0f0d0a090b0c1f0f0c0d0f1f0b0f0f0a09170c0f0d0f0c0c,
    0x010f0f091f091f170f0f0d0a0f170a090b0c170f09171f0c1f0f]) (n := 45)
  decide +kernel

/-- 74 leaves below this path. -/
theorem tile0105 : Checked
    (route [5, 6, 3, 12, 4, 8, 7, 11, 13, 8, 10, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0f170b0f0c090f170a0f080f0c17170b0f080f0c090a0f0f090f0b17080f0c270f080f0c0a0b0c,
    0x0c090b0a0f0f0c17170c0f0f0c0b0d0f0f0c0f0f0c0f080f0f0c0e0d0a0b090c0f0f08170c0f0817,
    0x0b091f0f0f0b0c0f170b0f0f0b170e0c0a1f1f0c0f0f081f0c0a0b0f0f0f0c0b0f0f0c0f0f0c0f0f,
    0x01170f0f0b0c0f0f0817170b0c0a171f17090a171f0c1f0f0f0a0c0a]) (n := 45)
  decide +kernel

/-- 69 leaves below this path. -/
theorem tile0110 : Checked
    (route [1, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0b0f0b17090f0d0a17170a0f0b0c0f0d0d0c1717170f0c0a0c0917170f0c0c17090b170f0c0c0b,
    0x0c090f0f0f0a0f0d0d0f0c0f0f0c09170c0c171f0c1f171f0f0d0a0c170d1f0f0d090d2f170c170f,
    0x0c1f1709170a0d0d0f0f0917170c17170a17090f170a17090c0f0d0d0b0c170f1f0c0b0f0f0c0f0d,
    0x01171f0c0f0f1f0a17090b1717170a17090b]) (n := 45)
  decide +kernel

/-- 18 leaves below this path. -/
theorem tile0154 : Checked
    (route [4, 12, 10, 1, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f170a0f0b171f170c0e0a170c1f0b0f170a0f0c170b0817170f0b0a170c170b09170c]) (n := 45)
  decide +kernel

/-- 42 leaves below this path. -/
theorem tile0160 : Checked
    (route [7, 10, 12, 4, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0e170c0b0f0f0f17170a0d08170c0d2f27170c170b0e170c171f170e0e170c0f0d0a0d3f0b091f0c,
    0x171f1f08170b0e270f0d0a0d170c0f0f0f170c080d17170c170e17170c0f0d0a1f170e0c0d0e171f,
    0x010f170d]) (n := 45)
  decide +kernel

/-- 27 leaves below this path. -/
theorem tile0186 : Checked
    (route [4, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0b1f0f0c091f0f090f0c170d0a170c170f080f0c270a1f0b170f0a0f0d0f0a0d170c0f0f0a0c0b0e,
    0x011f0f0b1f0d0f0c1717170d0f0c]) (n := 45)
  decide +kernel

/-- 55 leaves below this path. -/
theorem tile0255 : Checked
    (route [4, 6, 3, 12, 4, 7, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f0c0f0c0f0a0a17170b0f0c0f0f0b0f0a0f0c0a090917170a170e17170a170e091f0c0b270d0d,
    0x090f0f17170f0e090d081f0c0b0d17170c17170c0b1f170e0c0f1f080f0c0f0d0f0a0a1f170c170c,
    0x010f0f0f0f0f0a0f1f080c0d080f0f0f170c170c0d080f0f170a08170c09]) (n := 45)
  decide +kernel

/-- 9 leaves below this path. -/
theorem tile0263 : Checked
    (route [5, 11, 7, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0d0f0c1f170f0909170c0d170f0c0a]) (n := 45)
  decide +kernel

/-- 59 leaves below this path. -/
theorem tile0336 : Checked
    (route [8, 5, 4, 12, 2, 11, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1f170c0e0b08171f0c171717090a0f17080f0f08170b0f1708170b090d0c0f0f0c0f0f0c090b0c0e,
    0x0b0e0c0d0f0f081f170c1f170c090d170f0c0b0b1f172f0a170f0b27170f0c170f080b0a0d0c0e17,
    0x010f170d2717170d0a0f0f0a170b1717170c0f0a0d1f0f0f0c0a080f0f0817090f0f08170d0a]) (n := 45)
  decide +kernel

/-- 63 leaves below this path. -/
theorem tile0357 : Checked
    (route [12, 9, 11, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c091717170d0a27090b08171f170d0a171f1709170b0a091f0f090b0b1f1f1709170b0c0e090c0d,
    0x080f0d0f0a080f0d0d0a1f1f1f1f090c17170d0b0c0e0f170d271f0a170d0d17171f17080a0c171f,
    0x1f170d0d0c27271f091f0b0c090f0f170d0f0d0d1f1f17090c1f0b08170f0f0f1f080c0d08171717,
    0x010f1f0d2717]) (n := 45)
  decide +kernel

/-- 23 leaves below this path. -/
theorem tile0393 : Checked
    (route [6, 5, 6, 4, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x17170c0b0f170c0f0f0c0f0f0c0a0b090f0f0c0f170c0a1f0f0e0b0f0f080f0f0c0a1f170e0b090c,
    0x01170f0f0c0a]) (n := 45)
  decide +kernel

/-- 18 leaves below this path. -/
theorem tile0433 : Checked
    (route [10, 1, 10, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f170c171f0a0f0f0c0c0b17170c090f170c0f0f0c0c0f170c0f0f0b0c0a1f1f0c090a]) (n := 45)
  decide +kernel

/-- 26 leaves below this path. -/
theorem tile0466 : Checked
    (route [4, 10, 1, 11, 6, 0, 2, 3, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170b270f0a0a170d0d270c0e2f0b370f17081f1f0e0f0d0d1f0b1f0c0e1f0b091f0c170f0b170a0d,
    0x016f0f0f0f170c0d080f2f0a]) (n := 45)
  decide +kernel

/-- 47 leaves below this path. -/
theorem tile0498 : Checked
    (route [13, 3, 0, 1, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0a0d170c0e0b170c0c0a170f0a0f170a0d17170e0f170b0c0d0f0f0d0c170f090f0a0f0c0a0d1f0c,
    0x0f09170c0b170c0c170f0f090f0f0c17090c0d17170c0f0f0a17090c270a170d0d0f0f0a17171f0f,
    0x010f0f0b170f0f0c0f090b0c170f]) (n := 45)
  decide +kernel

/-- 71 leaves below this path. -/
theorem tile0584 : Checked
    (route [0, 1, 11, 9, 13, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x270f0b0b0d1f0f1f0a0b0917171717090d0d0c1f1f170f080f0c1f1709090e0d270c0a0f170d0c0d,
    0x0f0c17090c170f170c090a1f0d0f0d0d0a1717270f0d0d170b170c0e170b0f0c0c0b170f0b170f0a,
    0x091f170d0f0f0a09170c0b0c171f0c271f17090c270d0d0f0f0f090f170f0f0c090d0c0d0f0f090f,
    0x01170f0f0917170c17090f0f0a17091f0d0c0d0b0f0f]) (n := 45)
  decide +kernel

/-- 34 leaves below this path. -/
theorem tile0718 : Checked
    (route [0, 3, 1, 2, 4, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0b17090d1f0b0c0e0f17170c0d1727170c0e0d1f1709170c1f170b27091f0f09170f090b0c0e0d0a,
    0x01270f0b170c27170b27090d0f170d270d170b17170d170b091f0f0f]) (n := 45)
  decide +kernel

/-- 46 leaves below this path. -/
theorem tile0736 : Checked
    (route [9, 0, 10, 1, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170d0f170c0f0b0d0a0c0e0b1717170f090a0b1f0f0b17170f091f0d0c170f170d170d0c0b0a0b09,
    0x0f0f08090a0b0f1f0c2717170c0a0d0f1f0a0f0b0f1f0a170b170f0f0a17080d0c0a0d1f1f170b0f,
    0x010f170a1f1709170f0f0d0c]) (n := 45)
  decide +kernel

/-- 12 leaves below this path. -/
theorem tile0837 : Checked
    (route [2, 8, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x010f170f170f0f0f0f0f0f0c0c0e0c0e080f0a09080f0a09]) (n := 45)
  decide +kernel

/-- 12 leaves below this path. -/
theorem tile0889 : Checked
    (route [11, 1, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x01170f0f170f0d0a0b1709170f2f170b0c17090a0b17090a]) (n := 45)
  decide +kernel

/-- 50 leaves below this path. -/
theorem tile0908 : Checked
    (route [0, 8, 5, 4, 3, 10, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x1f0c090f170c171f0c08171708172f0d0c090b170f0f0c091f170f0c09080a171f170a09170e0e0e,
    0x091717090f170d0c0b171f1f0c0b081f171f0a1717090c27270a080b091f27170c090a0d0f170c0f,
    0x01171f0c171709170d0a1f1709270c1f0a0d0f0f]) (n := 45)
  decide +kernel

/-- 53 leaves below this path. -/
theorem tile1209 : Checked
    (route [8, 2, 0, 11, 8, 6, 9, 7, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170f091f0b171f0b080c0d0d0f0f170c1717170c080d0d0f0f0b170d0d1f17170f0c0b0d170b0d0c,
    0x0f090b0817170827090b1717091717090b170f091f17090b08170f0f0817090b0f0f0817090b0e0e,
    0x011f0f0f0d1f0c170b0d0f170e17170e0b1f0c0f170b17091717]) (n := 45)
  decide +kernel

/-- 72 leaves below this path. -/
theorem tile1285 : Checked
    (route [6, 0, 11, 1, 6, 2, 0, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x170f0c091f0b0d1f270b0f1708170e0a1717170a170b0d0c170f0f080b0f170b0c1f1f0c0b090d0c,
    0x090b0f0f09170f090b0c0d1f1f270d0a0f170d270d0c17270c0b0b090f1f0f170c1f0b090d170f0c,
    0x0f0b2709080a0d17170c170f091f17090b170f0c17170b080a0d0c0d0f0f170c0d170f090f0f0817,
    0x011717170c0d1f170c170f0817092f17090b1f0f0f0b090f]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
