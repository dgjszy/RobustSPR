import SPR.N8.Atlas566.Check01

/-!
# Kernel checks for 988 leaves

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
theorem tile0009 : Checked
    (route [4, 1, 8, 11, 3, 9, 6, 8, 0, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0e17091f0a170b1708170c0f0b0f0b0f0c]) (n := 45)
  decide +kernel

/-- 58 leaves below this path. -/
theorem tile0069 : Checked
    (route [13, 0, 3, 1, 4, 12, 11, 10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0e1f170a170c0f0f0f0f0f0f0a0908170c080d0f17170908170c170a170d0f0d0f0a0d0e170c0b,
    0x1f0c0f0f0f0d08170c170a0a0d170f0f080f0c080f0f0c0f0f080f0c0b09170c170a170d0f0d0f0a,
    0x010f0f080f0f090f0a0f0d0d0f0f080f0d0a170c0f0f0c0f170f170c0f0f090f0c090d08]) (n := 45)
  decide +kernel

/-- 73 leaves below this path. -/
theorem tile0079 : Checked
    (route [13, 8, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0f0a0f0c0f0f0f0d0f0d0f0a0d170c0f0f090f0d170a0f0b0f0c080e0f0b0f0c0b09170c080f0d,
    0x0f0f090c0f1f09171f0c0f0a0f0d0f0a0d0f0f0a0f0b0c0f0f090f0d0f0c170f0c0f0d0a080b0f0f,
    0x0c0f0c0f0f0d0f0f0d0f0f0b0f0d0f0f0c0a08090f0f090f0c0f0d0f0f090f0c080f0b0c0e0f0f0a,
    0x010f1f0f0a08171f170f0c0f0b0c0f0a0d09170f0c0c270d0f0f]) (n := 45)
  decide +kernel

/-- 59 leaves below this path. -/
theorem tile0207 : Checked
    (route [11, 12, 3, 9, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f27170b0a1f08270e0b2f170f0b17080b090a0c0b170f0f0c0a27171f270b27090a0c0b090d0c0e,
    0x171f1f0f090b0a0f0f0b09170f17080f1f081f090b0d0f0f0c171f0c0a0f1f170b1f090a271f1708,
    0x010f170c171f0c17090b17170c17171f170b0b17170b090a17170b090b0c171f0b172f0b0c08]) (n := 45)
  decide +kernel

/-- 5 leaves below this path. -/
theorem tile0231 : Checked
    (route [12, 9, 0, 4, 11, 12, 8, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f170f0f1f090d0808]) (n := 45)
  decide +kernel

/-- 74 leaves below this path. -/
theorem tile0273 : Checked
    (route [9, 10, 5, 6, 13, 3, 4, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x17170c0a170f0f080a09171f170c170f0c090e0c0f0f0a0f170c1f0c1f170c090e08170f080c0b09,
    0x170c0b0c0e080f1f0f0c170b0e1f08170c0c1f0f0f0f0c17090e0c0f170a0c0f170c0f0c080f0f08,
    0x090f1708170f1709170c0e0f0d0d0b0c0f0f0a170c0f0f090f0f090f0f08080c0f0f0c1708170f08,
    0x01170f0f080f0f080f0f0a09080f0d0d170f0f081f0c0e0f1f170c0e]) (n := 45)
  decide +kernel

/-- 1 leaves below this path. -/
theorem tile0292 : Checked
    (route [4, 12, 10, 4, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0117]) (n := 45)
  decide +kernel

/-- 32 leaves below this path. -/
theorem tile0312 : Checked
    (route [3, 11, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0d1f171f0f091f0e0a0c27170d0d08172f1708170e0c27270c0d091f0f09270f09170d0c17090b,
    0x010f1f17090d1727171f08170d0a270f090f0b0e0d0c1f17]) (n := 45)
  decide +kernel

/-- 30 leaves below this path. -/
theorem tile0429 : Checked
    (route [13, 8, 9, 2, 3, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f170a170b170f0a0d170c09171f0a170c0f0b0b171f0a170b1709170c170f090d1f0b170c08170c,
    0x010f170f0a0d170b170c1f0d0f170b0f0a0d1f0c]) (n := 45)
  decide +kernel

/-- 60 leaves below this path. -/
theorem tile0457 : Checked
    (route [3, 1, 9, 0, 10, 1, 2, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0a0d0f0c0b080c0f0f0f0908170d170a170d270f0d0c0f0f0c0a0d1f170c170a170c0d1f1f0c0c0e,
    0x0f170c0b0c090d170a080d0f0f17170c0d09170f0f0c0f0f0f0f0c080d09170c0f0a0d0f171f090f,
    0x01170f1f0f0a0d0817170a0c171f0f0f09170c08170a0d0f0c0b1f0f0a0d1f0d0f0c0f1717170f17]) (n := 45)
  decide +kernel

/-- 40 leaves below this path. -/
theorem tile0481 : Checked
    (route [4, 6, 10, 8, 11, 0, 9, 3, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0e0b17171f08170c0a170f17081f0f09170b170d0f0d0d0a0e170b092f0c17170c17170c1f090a0d,
    0x012f170c1717270f0d0d0e170c080f0f0f0f0f170c080d0d080f1708170d270c170d0d0e1f172f0a]) (n := 45)
  decide +kernel

/-- 38 leaves below this path. -/
theorem tile0556 : Checked
    (route [2, 3, 1, 0, 10, 12, 4, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0e170f172f080d170c0e0b0c0d17170c0f0f170b0c0f0d170f0b0c1f0a08170d170a0f0d0f0d0d,
    0x0117170f0f170908170f0e0f0f09170f17170c080e0c080b0d0f0f0c0f0f0f0f09080d1f]) (n := 45)
  decide +kernel

/-- 15 leaves below this path. -/
theorem tile0562 : Checked
    (route [10, 8, 0, 10, 12, 4, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0c170f0f0a0c170f0c0f17170f0c0c0d0f170c0f0d0f0a0d0e0c0b]) (n := 45)
  decide +kernel

/-- 21 leaves below this path. -/
theorem tile0626 : Checked
    (route [9, 9, 7, 8, 6, 4, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x1f171f0e0c0d171f0f170c0c0e0c0f170c0f0f0f0f0c0c0e0c09271f171717170f0c0c0e0c0e0c0b,
    0x011f]) (n := 45)
  decide +kernel

/-- 77 leaves below this path. -/
theorem tile0646 : Checked
    (route [9, 5, 13, 7, 4, 6, 8, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x2717090c0b090f0f0e270c17170f170e0c0a0917170c0f170c09080f170c0b171f0c27091f0b090b,
    0x0c080a0f1f0c0f1f0f090a0f0f0a0c1f0f0c080a090b170f0f090c1f0f0c17090a0f0f0f0e0f090a,
    0x0f0f0a0e170c170f0a08090a170f170c0a27080f170a0f1f0a170f0b090e0f1f17090e0c17270a17,
    0x011f0f170e0c17170c08171f0c09170f170c0e170c1f17090f0c0a1f0f0a0f0c080f]) (n := 45)
  decide +kernel

/-- 28 leaves below this path. -/
theorem tile0678 : Checked
    (route [13, 1, 0, 9, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x17170a170d0d170c0a0b0f1f0a0f0c170f170a0c0b0f0f0a1f0f0f0f090a0e0b1f0c0a0d0f0f0a0c,
    0x0117170c171f0c1f0c0a0f0f0b0f270a]) (n := 45)
  decide +kernel

/-- 78 leaves below this path. -/
theorem tile0683 : Checked
    (route [13, 8, 0, 9, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0d0d0a1f0c0b170f0f0a0a0f0c170f0f0a0c0b0f0f0a171f170c0e0b170c0a0d0817170f0a0d0c,
    0x0f0f090c0f0f0c09170c0e0b0a0d0f170c0f0f0b0c0f0f0c170c1f0d0a1f0f170f0b0a170f090c17,
    0x0b1717170a0f0c0b0f0c0a0d170f0f170c0a170c0e17170c170f1f0a0c0e0b0f0f0f0c0e0f0c2f17,
    0x011f1f17090c0f0f090f0c0c170f1f0917170c0f0a0d0a1f0c0b17170a170c17170f0c0a]) (n := 45)
  decide +kernel

/-- 60 leaves below this path. -/
theorem tile0804 : Checked
    (route [8, 5, 7, 2, 4, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x17170c090f0f0c0e0b0c0e080f0f0f0f080b0f0b090f0f080f170f0c0f0e090b0f0f0f08080b080a,
    0x0f17090f0f0c0f0f170c0b090e0f0f17090e0c170f09170f0f0a090b0f1f0f0e0b17170c090f0f0c,
    0x010f0f0817171f0b0e090f1f090c170f170b090f0f0f080c0f0f0c170e0f170c170e0f0b0b090c0e]) (n := 45)
  decide +kernel

/-- 14 leaves below this path. -/
theorem tile0861 : Checked
    (route [2, 1, 4, 7, 8, 2, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x010f0f080f0f170c0d0f0a090f17080f0f0d1f0d170f0d0b09170a08]) (n := 45)
  decide +kernel

/-- 42 leaves below this path. -/
theorem tile0980 : Checked
    (route [7, 13, 9, 4, 1, 0, 8, 7, 4, 11, 2]) := by
  apply checked (s := stream [
    0x1717090f0b0d0f0f0a17090f0b0d17170d17170d170b09170f090f0b17170a1f091f0b0e0d0c0a09,
    0x170b1717170d0a0f0b0f270a0f0b090c171f170d091717170f170c0d090e0c0a171f0d170b0f0f09,
    0x01171709]) (n := 45)
  decide +kernel

/-- 24 leaves below this path. -/
theorem tile0990 : Checked
    (route [0, 8, 10, 3, 1, 9]) := by
  apply checked (s := stream [
    0x0f170c0f0b170d1f0d0d0c0a17270f0f0c0c0e0c0f0f170c0a170f0c0c090f1f0f0b0c170f0c0c08,
    0x0117170f0b1f0f0b]) (n := 45)
  decide +kernel

/-- 27 leaves below this path. -/
theorem tile1038 : Checked
    (route [0, 11, 8, 8, 10, 3, 1, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x1f080a1f17081717080b0c0d0c0e0f170f0f080c0a17170c272717170c27170c170d0d0a0c0e0d0b,
    0x011f170c17270c0f0f0c1717170b]) (n := 45)
  decide +kernel

/-- 58 leaves below this path. -/
theorem tile1142 : Checked
    (route [11, 5, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x082f0b0b0f0f0f0b270b0b090a1f0f080f0a1f17080f0f08170b0a0b0f0f081f0f170b0a0b09080d,
    0x0f08170f0f0e0d170c17170c0b0b090a0f0f091708170f0c1f082f0b0b17370b090f0f081717091f,
    0x011717170e0d1f0c171f170c0b0817270d1f0c090f170f08170c0b1f1f270e0d270c0b0f]) (n := 45)
  decide +kernel

/-- 64 leaves below this path. -/
theorem tile1171 : Checked
    (route [4, 12, 3, 10, 7, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x09170d170a081f0c1f0f17080c0f27081f0c0b270c09170f09170c0d172709170c0a0f0f090d0d0e,
    0x0d170a0f0d0d0e09270c0f0f0f170c0f0f0f0f170c090c08090d1717171f09080d1f0c0c0d170f0f,
    0x080d0f0f0d0f0b0f0c0f0d0f0a0f0d0d0f0f0d1f0b0f0f0f0f1f0c0d080d1f170c0f1708170c0b17,
    0x010f0f0f0f170c0d]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
