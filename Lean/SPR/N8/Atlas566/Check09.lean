import SPR.N8.Atlas566.Check02

/-!
# Kernel checks for 1004 leaves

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

/-- 22 leaves below this path. -/
theorem tile0106 : Checked
    (route [12, 6, 3, 12, 4, 8, 7, 11, 13, 8, 10, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0a0f0f0f0908090f0f080f0f080a0f0f0f080a17170c0b090c0d0f0f0f0f0a170b0d170c0d17080c,
    0x010f0f17]) (n := 45)
  decide +kernel

/-- 12 leaves below this path. -/
theorem tile0144 : Checked
    (route [4, 13, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01170f0f090f0b1717090a0e170c1f170b0f0c090f0c0f0b]) (n := 45)
  decide +kernel

/-- 24 leaves below this path. -/
theorem tile0206 : Checked
    (route [13, 4, 12, 3, 9, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x17170a0917170f0c0f0f0a09170f090f0c0b0e0f0f0f0b0f0c0a09170c0b170f091f0f0c0f0c0b08,
    0x010f0f0c0f0f0c0a]) (n := 45)
  decide +kernel

/-- 83 leaves below this path. -/
theorem tile0280 : Checked
    (route [13, 5, 3, 4, 11, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f0f0d0d171f0f0f0f0f080f0a0d0e0b0c17170a0f0f0c270f0f080f0f0b0a0c0e0b09080f0d0a,
    0x0e0f1f0c170f0c17170a17170a080f0f090f08170f0f081717090b0e170f0c0f0d0a0d0c0e0b0908,
    0x170f1f0c0f0d080f0a0d0e0d0b09170f0c170f0f080c2f0f0f0c0f0f0c0a0f0f080f0f090a080b0c,
    0x0f08090c08170d0d170f0f0c17090c0f170d0f0f0c0f0f0c0a1f0d170f0f080f0f090f0f0c0a080c,
    0x010f0f0f0f0f]) (n := 45)
  decide +kernel

/-- 33 leaves below this path. -/
theorem tile0286 : Checked
    (route [13, 4, 3, 4, 12, 7, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0a0d0f0f0f0f170c0d0d08171f1f080e1717080b170c0f0d0f0a0d090e171f1f08270a0e170c0b,
    0x011f170a17170a09170c0f17170c080f0f170c0f0c08170d0f0d]) (n := 45)
  decide +kernel

/-- 18 leaves below this path. -/
theorem tile0456 : Checked
    (route [2, 0, 10, 1, 2, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f170b0f0d0f0c170f0c171709170f0d170d170a0b090f0f0b0a0f17090f0f080c0c0e]) (n := 45)
  decide +kernel

/-- 50 leaves below this path. -/
theorem tile0489 : Checked
    (route [1, 12, 4, 2, 11, 6, 3, 0, 1, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0b0d270c1f0f170a0b1f0c080f17170b081f0c170a0f0d0a170f0f0a080f0d0f0a0f0a0d0d270c0b,
    0x0f0f0917170a0b170c0c0f0f0f0c0f0f090f0c0f0f0f09080f0c0a080d170f0f0f09080f0f0f090a,
    0x010f170f0c082f170f0c0c170f0c0f0a0f0d0a0d]) (n := 45)
  decide +kernel

/-- 5 leaves below this path. -/
theorem tile0494 : Checked
    (route [5, 4, 9, 11, 6, 3, 0, 1, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01270f0a170d1f0f090d]) (n := 45)
  decide +kernel

/-- 92 leaves below this path. -/
theorem tile0512 : Checked
    (route [8, 12, 4, 3, 2, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0b0f0f0f0f0f0f0c0f0a0d081f0c2f0b080d1717170c0f0c170b170d08170a170d0f0d0f0a0d0c0e,
    0x0c080f0a0f0d0f0a0d0c090f0f0f0f170c170a0d0d080f0f0f170c08170d0f0a08170d0f0d0f0a0d,
    0x0f0d0f0a0d080f170d0f0f0f0f0f0b0c08080f0d0f0a0d170f0f0d0f0d0f0a0d0f0f170d080f0f0f,
    0x080f17080f0c0c0e0f0f0f0f0c0f0a080d170c0b0d0f1709170c0f0f0f0c080f0c0b1f0d0f0a0f0d,
    0x010f0f1f0c170a0d170f0a0d0f0f170c0f0c0f170f0f0c09]) (n := 45)
  decide +kernel

/-- 37 leaves below this path. -/
theorem tile0558 : Checked
    (route [13, 9, 3, 1, 0, 10, 12, 4, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1f170d171f0f0d0b080f0f0f0817090e17170f08170c0e0b0f0f0f0a080f0a0d0c1f0c0f0d0d0e0b,
    0x011f171f0f0d0c0f0f0d0f0c0c0e0f0f0c0f0d0f0c0f0f0f0f0f0f090c080d170c0d]) (n := 45)
  decide +kernel

/-- 33 leaves below this path. -/
theorem tile0593 : Checked
    (route [3, 4, 1, 11, 9, 6, 7, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x09171f090c272f092f0c080d0f0f0f0f0d080d1f170c0d17171f0e09170c170f170e09170c080d0a,
    0x010f1f17170c170f0c0d080d1f17092f0c170b0d17170e1f1f0e]) (n := 45)
  decide +kernel

/-- 61 leaves below this path. -/
theorem tile0636 : Checked
    (route [13, 10, 1, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0a27170f0a0f0f0e1f0c0d0d271f0d170c0a091f17091f0f0f0c0f090d170c0d1f1709170d0a080a,
    0x090e1717170f0d0a0e0f0c0f0f0a1709170f0c0f0f0c17090d0f0f090c0e0d0f17091f0d170c0f0a,
    0x171f1f0c0d0a0f17170c0a090f1f17090a080f0f0c27171f0a0c0d0f0f1f0a0c0b0f0f0f0f0a0a0c,
    0x0117]) (n := 45)
  decide +kernel

/-- 31 leaves below this path. -/
theorem tile0657 : Checked
    (route [12, 3, 7, 13, 8, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c0d0a0f17090f0c0f0c0a0f1717170c0d0a17170f170c0d170c0d170a0a090e1f0f1709170a0e0c,
    0x010f0f0a0f0a0f170a0f170d0a0917170f17170c0a17]) (n := 45)
  decide +kernel

/-- 61 leaves below this path. -/
theorem tile0750 : Checked
    (route [13, 5, 4, 9, 7, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170c171709090a17170b0f0f0b090f0f090f0c0f0f09090a08170f170c17091f1709080a1f0b0b09,
    0x0c0f170f0f09080d0f0f080c091717081f1708170b090f170f170b090d0c080a0f1f0a1f090f0f0a,
    0x0f170a0c17170c170b09170f091f0c170b170f0a170b170f0a170b08170f0a170f0b0b090d081f0f,
    0x012f]) (n := 45)
  decide +kernel

/-- 30 leaves below this path. -/
theorem tile0756 : Checked
    (route [2, 8, 11, 11, 0, 13, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c0f0f0f090a170c0b091f0f0c0f0c170f090f0f0a0f0b0f0c0b09081f171f1708090e1f0c0a0e0d,
    0x0117170d1f0f0c0d17170c170f0c0f0c170f0c0f]) (n := 45)
  decide +kernel

/-- 50 leaves below this path. -/
theorem tile0874 : Checked
    (route [3, 1, 2, 4, 7, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x1f1709170d170d0c080f0f090f0d0f0f090d170a170f0d0f0d0c171f0c0f0d0f0d0f0a170d080a0d,
    0x0d0c1f1f0d17170c0d170e27170d170e0917170c1f09170d1f0d0c17170c1f0d170e0f170a170909,
    0x010f17171f0c0a0d1f17170c1717092727090c0a]) (n := 45)
  decide +kernel

/-- 70 leaves below this path. -/
theorem tile0931 : Checked
    (route [4, 7, 4, 8, 7, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0f0d171717170d0c090d171f170e0d0f0f0d170f0c1717090d0f0f0c0a0f0f0c170d0e0d09080a09,
    0x0c170d0d17170f090d0e0d0c173f0c0f170d170f0d1f270d0c0d0a272717170f0d0d0a0c0e09080f,
    0x0d171f170e0c0d17170f0d0d1f1f0e17170f0e0f0f090d0d0a0c09170f170b1f0a0d0f170d171717,
    0x010f170d1f0f0f0d0f170f0e0c0d091f0a080f0f]) (n := 45)
  decide +kernel

/-- 44 leaves below this path. -/
theorem tile1001 : Checked
    (route [9, 1, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0c0b170f0c0c0e0c170f091f0b1717091f0b0f0c0c091f1f0b27091f09170f0c1f091f09170c0c08,
    0x0a0b0f170b0917171f0c170b1f090a0b0f0f0d0f0c0f0c1f0f0f080c170f0c09170f0d170b170917,
    0x010f0f0c1717170c]) (n := 45)
  decide +kernel

/-- 2 leaves below this path. -/
theorem tile1006 : Checked
    (route [5, 5, 13, 4, 2, 6, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x010f0f0d]) (n := 45)
  decide +kernel

/-- 55 leaves below this path. -/
theorem tile1048 : Checked
    (route [8, 10, 6, 5, 0, 13, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0e0c08171f170d1f0b1f090a0f1717090e170c0c170d2f1f170c0f0d0a170f0c170d09080b0d1f0c,
    0x170f080c0a470917171708170f08090e170c0c1f0d17270f0d0a1f0f0d09171f17080f0f0b09170c,
    0x01171f17090a17171708170c0e0c271f0c0837170f0c0c1f170c080b1717]) (n := 45)
  decide +kernel

/-- 10 leaves below this path. -/
theorem tile1049 : Checked
    (route [13, 5, 0, 13, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x011f0f0c1f0f0c0b170f0c09170f090f0c0b0f0c]) (n := 45)
  decide +kernel

/-- 57 leaves below this path. -/
theorem tile1200 : Checked
    (route [13, 0, 11, 8, 6, 2, 7, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0b1f170827091717090b0b17170b0c091f17080f17090f0c0f0f08170b08170c090a0d0f1f0d0c0d,
    0x0a1f0d1f0c0d170f1709170c0d170c0f0f0817170b090f17080f170b09080f0f080c17170f091f08,
    0x010f0f0c0f0f0f090d0f0f0f090d170c0c0f0f0d0f0f0a0f0c0c0a0d170f0f0c0917]) (n := 45)
  decide +kernel

/-- 44 leaves below this path. -/
theorem tile1241 : Checked
    (route [13, 2, 1, 4, 7, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x090a171708170b1709170f0b1f091717170817090e1f0b170f09170b08171708170b090d0a0e0c0d,
    0x090b1f270f1f0a1f09170b0d0a0b170f090f0b1f0f09170f090f0b270f0b081f0f0b090a0e171f17,
    0x0117171717080c27]) (n := 45)
  decide +kernel

/-- 80 leaves below this path. -/
theorem tile1319 : Checked
    (route [8, 2, 0, 8, 9, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x1f080a090f1717170f0c0c0e0e0c0e0f0f170817090e17270f17170f0f0c0c0e0e0c0e0a09080a08,
    0x0f0c0c0e0e0c080a090e0f170f0f0f0f0f0c0c0e0e080e0f0f0f090809091f17170c17170c080f17,
    0x0f0f080f09080f0f0809080f0f0f0808090e0a171f0f170f0f0c0c0e0c0e080f170f09170f0f170f,
    0x010f0f080f09170f0f080f0f080f09080f0f08090e080f0f0f0908090f0f080f09170f170f0f080f]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
