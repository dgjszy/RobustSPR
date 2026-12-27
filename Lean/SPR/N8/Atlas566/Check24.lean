import SPR.N8.Atlas566.Check17

/-!
# Kernel checks for 1034 leaves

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

/-- 84 leaves below this path. -/
theorem tile0031 : Checked
    (route [6, 9, 3, 8, 10, 1, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c0c0b1f0f0d0d17170a270f0c0c1f0f0b0f0f0b17170b17090a0c17170a0f0c0c0b09170f0c0c,
    0x0a08170c0b0a0c0f170f0d0f0f170a0c0b0a170f0b1f0f0c0f170a0f0c0b0a0c09170f0a170b170c,
    0x0d0b0a170f1f0a0f0f0a0c0d0f170f0c0a0b0f170f090f0c0f0a0d170f0c080f170f0a0f0a0d0f0f,
    0x0f0d0a0c1f0f170a0c091f0f0f0c0a1f09170c0c0f1f0f0b0c0f170f0d0f0a0d1f0f1708170a0f0d,
    0x01170f0f0d0a1f17]) (n := 45)
  decide +kernel

/-- 3 leaves below this path. -/
theorem tile0116 : Checked
    (route [5, 12, 2, 5, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f090f0c]) (n := 45)
  decide +kernel

/-- 9 leaves below this path. -/
theorem tile0326 : Checked
    (route [12, 6, 10, 13, 12, 2, 4, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f1f0f170c0f17080f0c090d080d170c]) (n := 45)
  decide +kernel

/-- 74 leaves below this path. -/
theorem tile0463 : Checked
    (route [8, 2, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c080f0f0d170c0f0f0c0f0d170d0809170f0c0a0f0f090f0c0c0b0e0f0f170f0f0c0c0e0e0a08,
    0x0d0f0f0d0c0f0f0d170d0f0f0c0d081f170c0a090f0f0f170c0f0d09080f0a0f0d0f0d1f0c0c0f17,
    0x0e0e0c1f1f0f0f0c0c0e0a0e170f0f0f0c0f0d0f0d0f0c09080f0a170d1f0f0f0c0f0d080f0a1717,
    0x011717080f0c0f0a170f0c170f0f08170c0d1f0c090f171f0f0f0c0c]) (n := 45)
  decide +kernel

/-- 18 leaves below this path. -/
theorem tile0495 : Checked
    (route [1, 12, 4, 9, 11, 6, 3, 0, 1, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f2f1f17090c0a1f0f0c170c0f0f0a0f0c080c0f171f170b17090a170b0a171f0a0c0b]) (n := 45)
  decide +kernel

/-- 25 leaves below this path. -/
theorem tile0525 : Checked
    (route [5, 8, 11, 3, 9, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0e0c0f17170d0c0f0d17170b170f090a0c0d171f0f0b0a0f1f0c170d0d0f0f0d170b1717090a0c08,
    0x011f1f0a170b270e1f17]) (n := 45)
  decide +kernel

/-- 57 leaves below this path. -/
theorem tile0563 : Checked
    (route [7, 10, 12, 4, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f0f080c170d0f0f08170b0f0d170c0c17170c0a0b170f0c0d090f0f09170c0a171709170c0d0d,
    0x0f0c0a0d2717170f170c1f0a080d0e0b0b090c0d17170c170f0d0f27080f0a0c1f0d0b0f0f0f090c,
    0x010f171f0f170f170a0908090d0f170f170c170a080d0f0f0f080c0f0f0817170c17]) (n := 45)
  decide +kernel

/-- 81 leaves below this path. -/
theorem tile0602 : Checked
    (route [8, 11, 9, 6, 7, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0f0f0c0e0d0f17080c0d0a09080f0f0d0f0f170809170c0d0f0f0d170d0f17170809170c0d080c,
    0x080c0e080d0f171708170c0d0c0d170f0f17080d0c0f0f0d0f0f0f08170c0d0d0c0e0f0f0d17170f,
    0x0d0f170c170e0d0f0f0d0f0f08170c0f0a0d0c0f0f0f0c0d170f0c0f0f0e17170e0c171f0c0f0f0f,
    0x0f0f0c0d170f0e170f1f080c1f170e0e090f0f08170f0f080f0c0f0f0e0f0c080d1f0a090c0d0f0f,
    0x010f]) (n := 45)
  decide +kernel

/-- 77 leaves below this path. -/
theorem tile0666 : Checked
    (route [10, 9, 3, 1, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c0c080a0e0f0f0a1f0f0d0a0f0c0f170c0f0f0c0c17170b170f0c0f170a0b0c0f0f0c0c0a0e09,
    0x09170f0d0d0c0f170f0f090c0e0c1717170f0d0a0c0f170b170c0f0f0c0917170b0f0a0f0d0d0c0f,
    0x0c0e0c0f0f0b17170f0b0a0c0f0f0c0c08170f0f0b0f0f09170d0a0c0f0f09270b170c0f0f0b170c,
    0x010f170c0f0f090c0f0f09170d0f0f090a0d0f0c170f0b171f0a1f090c0f170f0f09]) (n := 45)
  decide +kernel

/-- 48 leaves below this path. -/
theorem tile0682 : Checked
    (route [9, 10, 11, 6, 8, 0, 9, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0a170b37170c0c0e170f0f0d0f0b170c0a090817170a170f0a0c0f170a170c080f170a1f0c090d0c,
    0x0f1f1f0c0d0f0f0c0f0f0a0a0d0f0f0f0d170b0a0f170a0c0917170f0c170d0a170c170f0f090f0d,
    0x011f1f17170b170f0b0d170f0b090c0a]) (n := 45)
  decide +kernel

/-- 40 leaves below this path. -/
theorem tile0770 : Checked
    (route [6, 11, 11, 11, 9, 1, 6, 0, 8, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0d170a0c0d17170f090d170f090b0f0f0d17170e0f170f0b0c0f0d0d17170f0f08090d0a0d0c0908,
    0x010f170f0f0c080d0f0f0d170b1717170f090f0d0d0f17080a0d0c0917170f0f0f080f0f0f0b0908]) (n := 45)
  decide +kernel

/-- 71 leaves below this path. -/
theorem tile0800 : Checked
    (route [3, 5, 0, 2, 4, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c0f0a08170f080f0f08090f0f080b170f0e0f0a17170e09170f0e1f090817170c1f0e0b0c090e0a,
    0x090e0f1717080e170c171f1f0b0e0f0f170b0e0817170b0c090f0f170f0c0c090f0a0f0f0817170e,
    0x0a1f0c270f0b0b090f0f091f081f0e17170c0f0f090e17170c1f0e080c1f1f17091f0e0c0f170c0b,
    0x01170f0f0f090a0e1f0c170f170c0e170c0817170f0b]) (n := 45)
  decide +kernel

/-- 42 leaves below this path. -/
theorem tile0818 : Checked
    (route [9, 0, 13, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f170c0a0f0b1f090e0a1f1f0f170f0b0a170c0f0f0f090a090e0d0c0f270c0b1717090f0c0c0b,
    0x2f0f0f170f090a0d0c0f170f090f0c0d0c0e171f0f0c0f0f0f0f080a170c0e0d0b091f0c17170f09,
    0x010f170d]) (n := 45)
  decide +kernel

/-- 70 leaves below this path. -/
theorem tile0838 : Checked
    (route [0, 1, 9, 8, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f1708080f0f0f0f0f0c0c0e0c080f0f0f0c0817170c0c0f1f0f0c0f0f0c0f0f0c0c0e0e0c090a0e,
    0x0d0f170f0f0c0e170a170f0c0c0d08090c170f1708170c0f0c1f17170c0c1f0f0f080c0c0e0e0c0f,
    0x0f0c080f170f0f0f08090f0a080d0f0f0f08171f170e091f0a080d0c090f0f0f0c080f0f0f081f0c,
    0x0117171717170c170a090e0f0f080c0e0f0c0f0f]) (n := 45)
  decide +kernel

/-- 9 leaves below this path. -/
theorem tile0910 : Checked
    (route [12, 4, 3, 10, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x01170f0f091717090c0d17271717090c0d09]) (n := 45)
  decide +kernel

/-- 38 leaves below this path. -/
theorem tile0956 : Checked
    (route [11, 8, 9, 4, 10, 1, 7, 8, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0d0a17171f0f0b0d0a0f1f17170b1717090a0b0d17170a170d170f0a0f0f0a090f0f090d0c0d0a08,
    0x0117270f0f0d0f0b0b0a0f170f0a170f0f0a090d0d1f1f090f0f0c0f0f0a090f0f090d0c]) (n := 45)
  decide +kernel

/-- 17 leaves below this path. -/
theorem tile0972 : Checked
    (route [11, 2, 3, 10, 8, 1, 7, 4, 11, 2]) := by
  apply checked (s := stream [
    0x010f0f09170a170f0a0d0f0f0f0a0d170d1717090a081f1f0d0f17090f0a0f0d0a09]) (n := 45)
  decide +kernel

/-- 86 leaves below this path. -/
theorem tile1040 : Checked
    (route [10, 1, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f170c171f0f0f0f080a0c0f0f0c080b0c0e170f0c170f0f080a170c0f0c0b170f0c0f0c080c0b09,
    0x0f0c0c0f0f0c080a0b0c0f0f0a0f0c0f0f0a170f0c1f0f0c0f0c0a0d170c0b0c080b0f170c17170c,
    0x0f0f0a0f0f08170c170f0f080b1f0c0f0f0b0f170b08170c0a0d0e170c0b0c0f170c0f0f170c170f,
    0x0c0a170f0c0f170c17170f080c1717081f170f0c0f0f0c080b0c0a0d0e0c0b170f0f080c0f0f0a0c,
    0x010f0f0f0c0c0f170c170f17]) (n := 45)
  decide +kernel

/-- 1 leaves below this path. -/
theorem tile1052 : Checked
    (route [4, 10, 5, 7, 13, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x012f]) (n := 45)
  decide +kernel

/-- 36 leaves below this path. -/
theorem tile1090 : Checked
    (route [11, 7, 1, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f0f0f0f170f080c0b0b0c0f0f170b0b091f1f373708270e0c0a171f0c17090b1f0f09170b090b0e,
    0x0117170c17272f0b1f090a371709171f0b17090f0f08270b0f0f0b090d0a0c0d]) (n := 45)
  decide +kernel

/-- 27 leaves below this path. -/
theorem tile1287 : Checked
    (route [4, 5, 7, 11, 1, 6, 2, 0, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0d1f0f0e0a0f171709170a0d0c0e17170f090b170f091f17090b17170f0e0b0c0e1f1f1f0c0e0b09,
    0x010f0f080f0a0f0c1f17170c1f09]) (n := 45)
  decide +kernel

/-- 52 leaves below this path. -/
theorem tile1291 : Checked
    (route [6, 8, 6, 2, 0, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0f0f08170c090f0f0c0f0f080f0e1f0c09080d0c17270d0f0c170f0c1f1f0c0d0f0f0c0f0c0c0e0c,
    0x170c1f0f1f0917270908170f0c0a0d0f0f0f09170f0c08170a0d0c09080d0f0f0c0f0f0d170d081f,
    0x010f17170c0d0f0f0c170f0f0808170a0f17080c090f0f08]) (n := 45)
  decide +kernel

/-- 20 leaves below this path. -/
theorem tile1298 : Checked
    (route [4, 6, 8, 9, 0, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x010f17081f0f17090f1709080d0f0c1f170c1f1f0c0f0f0c17170c09080d0f1f1f090d0f0c0c0e0e]) (n := 45)
  decide +kernel

/-- 49 leaves below this path. -/
theorem tile1323 : Checked
    (route [6, 2, 6, 4, 1, 0, 2, 4, 0, 8, 11, 7, 8, 9]) := by
  apply checked (s := stream [
    0x08090d0a0e0d080c0f1717080b1f17091f170f0e17090b080c2f271709271709081f17090b0c0b09,
    0x170917170c172708090a0d0f170d2717090f0f09171f080f0f081f0b090d0a170f09170f17080f0f,
    0x011717091717170f0e1f090d0a081f0f1708]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
