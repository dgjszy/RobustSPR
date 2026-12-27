import SPR.N8.Atlas566.Check34

/-!
# Kernel checks for 980 leaves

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

/-- 88 leaves below this path. -/
theorem tile0014 : Checked
    (route [3, 8, 11, 1, 10, 9, 6, 8, 0, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0a0f0d0d0f0c1f080f0c0b0f0f09170b0f0c1f0d0a170f0c0f170d0f0c0b0f0f09170d0f0c0a090c,
    0x170f0c0f0d0c0b1f0f0d1f0f0d170f0d0a0f0f0b0f0d1f0f0d0a0c0b0a090f0f090f0d170c0f0f0f,
    0x0d0d0f0f0f080f0c170f0c090d170f090f0d0f0a0f0d0d0c0b0a0f0f090f0d0f0f0c1f0f0a0f0d0d,
    0x17170f0a0c17170f0c0f0f0c09170a0b0c0f0d0f0d0d0f0f0d0f0f090f0d0c2f0f0f090f0d0f0a0f,
    0x010f1f0c170f17170c0f0f0c090d0b0c]) (n := 45)
  decide +kernel

/-- 65 leaves below this path. -/
theorem tile0170 : Checked
    (route [8, 5, 11, 12, 10, 11, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0d0a0e0f170d170f0d081f170d0e090f0f0f08081f0d0f1708170d090b0c0f0f170c170d0a0e0b,
    0x0d0f0a0d0a170f0f170b082f0f0d0d0a0e0c170f1f0f0908170d0a0f170d0f170f0d0a08170f0f08,
    0x0f0a0d09171f0d0e170f270f0d0d1f0f0b080a170f0f0f1709080d170f0f0b0a080817270f0a080f,
    0x012f170f0d170a0d271f]) (n := 45)
  decide +kernel

/-- 7 leaves below this path. -/
theorem tile0332 : Checked
    (route [13, 5, 13, 12, 9, 4, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01170f0b0f0c2709170f090b0f0c]) (n := 45)
  decide +kernel

/-- 37 leaves below this path. -/
theorem tile0380 : Checked
    (route [12, 4, 6, 12, 4, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0e0b0c0d170f0f080a0f0f0f08170f080a0d0c0f17170c17170c170e0a0d17171708170e0d0c0b09,
    0x010f0f0f0f0f080a08170f0f0c0f0f0c0a080b0f0f081708170f081f0e0a1f170c1f]) (n := 45)
  decide +kernel

/-- 67 leaves below this path. -/
theorem tile0381 : Checked
    (route [4, 5, 11, 6, 12, 4, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170f0f080c17170c090b1f0f17080c0f1708170f0e0c0b1f0f0f080c0f17081717080c0b090a0b09,
    0x0e0f0f080f17080b090f1708170b0f17081f0b090f17080e0c0d0a0b170f0f0c17090a1f1717090c,
    0x0c090b0a17170b171f170b0d170e0c170f0b171f0f0f080b0d0c090f170817170b0f0e0c17170b17,
    0x011f0f090f0f09170f0f080c0f17]) (n := 45)
  decide +kernel

/-- 53 leaves below this path. -/
theorem tile0390 : Checked
    (route [5, 11, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c0d171f0c17270c170a170d0c170d1717170e17080d0f0c0d0b091f170d0f0f0e17080f0c0d0a,
    0x0d170d0f170f0e0f0c0d0f0c0d1f17170c0f0a0c170d0f0d17170e0f0c0d080b171f0c0f0d170f0e,
    0x0117170f0a0c170d170f0e17080f0c0d1f1f170a0f0d0c170a17]) (n := 45)
  decide +kernel

/-- 37 leaves below this path. -/
theorem tile0576 : Checked
    (route [10, 0, 10, 12, 4, 8, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0a0d1f17170d0c171f0f0d0a170f0d170f0f0c0f0f0c080b0c0f0f170f0c080d0f0d0a0e0c090b,
    0x011f170f0d0f090c0f17170f0f0f0f080c08170a0d0c0d0f0f1f080c0f0d170a0f0d]) (n := 45)
  decide +kernel

/-- 77 leaves below this path. -/
theorem tile0614 : Checked
    (route [7, 8, 10, 3, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0a0f17090f0c1f0a1f170c17170c1f0c090f1709170c0a0f0f0c0f0a1f0f0a17170c0c0e0c0e0c0e,
    0x0f080f0f17080e0c0f0a1717170c0e170a0f0f17090c0e1f0f170f0f0c090d0f0a0f1f090c0e0c09,
    0x270c17170f17090c0f0b0a0f1f0c09170f0c1f0f0f090f080c0e171f170c0d171f17090c0e090c0f,
    0x010f1f170f0c090d1f0f0c0f170a0f0c0f170c170c090d0e0f0f0f0f090e090f0c0a]) (n := 45)
  decide +kernel

/-- 60 leaves below this path. -/
theorem tile0681 : Checked
    (route [2, 10, 11, 6, 8, 0, 9, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c170f0f09170d1f0a0d0f0f0f0f0c09080f0f0f0a080f0d0f0d0f0a0d1f0c0c17170c170c0d0908,
    0x0d0d170d1f0d0c090f0f0f0f0d0c170a0d0f0f0a170f0a0c0d0f0f170f0c08170a0d170f0a0d1f0d,
    0x011f0f0f0d1f0d0c0f0f0d170f0c0d0a0f0f0d170d170f0c0d0c0f1f170a0d170f0f0a0c0d0f1717]) (n := 45)
  decide +kernel

/-- 60 leaves below this path. -/
theorem tile0687 : Checked
    (route [4, 6, 8, 7, 9, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x27270f0f0c0c0e0c1f0f090f0c1f17091f0a1f08270c170f0a170c090d17170f0f0c0c0e0c0a0e0b,
    0x0f0c0c0e0c0e0f270f0c17090d0f1f0f090d0a1f0c1f0f0c17170c0f170c0b17170b0c1f170c090d,
    0x010f0f0a1f0f0a0d170c171f0a17170a091f0c170f08170c1f090f0f0c0f090a0d0f0f0a0f0f0a0f]) (n := 45)
  decide +kernel

/-- 39 leaves below this path. -/
theorem tile0712 : Checked
    (route [8, 2, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c0c0f0f08170c0f0a0f0f080c0f0f170f0f0c0c0e0e0c09080f0f0f080f0f0f0c0c0f0a08090a0e,
    0x011717080f0c0f0a0f0c0f0f080f17170c09170a0f171f0f0f0c0c0e0e0c090f0f080f0f0f08]) (n := 45)
  decide +kernel

/-- 79 leaves below this path. -/
theorem tile0826 : Checked
    (route [6, 5, 4, 11, 9, 0, 6, 8, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x090c170f0e170f0e0c0f0f0c0f0f080f0b0b090f0f090f090f0f081f0c0b170f0f090c0e0c080a09,
    0x0b0917170e270b0f0f081f0b09080c0f170c0f170c1717080b090f0f0c170e1f0f0f0c0b0f0f0c0e,
    0x0c0e0c0f0f170c091f170e0c0a082f1f090f170c170b170f0b090817170c0f0f0c091f0b1f0f0e1f,
    0x010f2709170a0f0f0c0f0f0c170e09170f0c0a0c17170c0f0f0c170e1f0b091717081f0c0f17]) (n := 45)
  decide +kernel

/-- 15 leaves below this path. -/
theorem tile0851 : Checked
    (route [11, 1, 9, 0, 0, 8, 2, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x01170f0d170917171f0f090a0b1f170a1f0d170f0a090f0d0d0c17170b09]) (n := 45)
  decide +kernel

/-- 37 leaves below this path. -/
theorem tile0900 : Checked
    (route [0, 5, 4, 8, 3, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x1f1709170e08270b0e09170f0d171f090d1717170d090f0e0e1f0f0d1717090d1727090f0e0e080a,
    0x01171f0a170d270d1f0f0e0e2f170d270d2f0e08171f0c1f0b270d271f080f0b0d2f]) (n := 45)
  decide +kernel

/-- 61 leaves below this path. -/
theorem tile0946 : Checked
    (route [0, 9, 4, 8, 0, 8, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0b090b0f0f170d17170d0a1f1f0f0b0a090d171f0f090f170d0f0f0d0f0d0a0b0d171f0d0d0a0c09,
    0x090f170f0d0d0f0d0a0c0f0f090f2f0d17170c0a270f0f0a0f0d0a090d1f1f0f0d0c170b27170d17,
    0x170f0a0c0f0a0f1f17170c0a0d0f0f0c0f0d0a090f0f0d170d170f0d0f0d0a27171f0d0f0f0d0a0d,
    0x011f]) (n := 45)
  decide +kernel

/-- 22 leaves below this path. -/
theorem tile0999 : Checked
    (route [1, 10, 7, 2, 1, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0a0b1f0c0f0f090c0f0f0c17091f0f091f1f0f0d0b1f0f0d090c0b0f0f0d0f0f0a09170c0f0c0c0e,
    0x010f0f17]) (n := 45)
  decide +kernel

/-- 34 leaves below this path. -/
theorem tile1024 : Checked
    (route [1, 11, 8, 9, 6, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x1f17080d27270c0b0b0d0c0b0f27170c0c1f170f0f0c17170d1f0c0d0f170d17170d0c0b0d0c0b09,
    0x010f0f171717170d0f0f0d0c0d0b0d0c271f17170c27170c2f080d2f]) (n := 45)
  decide +kernel

/-- 44 leaves below this path. -/
theorem tile1065 : Checked
    (route [13, 4, 3, 10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x1f17170b270a0d170c0b0e170c090f0f090f0c0f0c0f0f0f0f0a0f08170c0d0f170a090e0f0c0b08,
    0x08170c0d0a0e170f17170a0f0c0d171f17080e170c171717080e170c0a0d0e0b170c170f0f080f0c,
    0x010f170f0c0f170f]) (n := 45)
  decide +kernel

/-- 9 leaves below this path. -/
theorem tile1074 : Checked
    (route [10, 8, 7, 11, 3, 10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x011717081f1708170f0f0c0c171f0c080a0c]) (n := 45)
  decide +kernel

/-- 45 leaves below this path. -/
theorem tile1080 : Checked
    (route [0, 9, 5, 8, 6, 9, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x1f0f0c0c0e0b170f170c0c170d0f0d0f0f0b0c1f17170c170d0c170d170d27170d0b170f0c0c0b09,
    0x0f0f080f0d0c170f0c0f0d0f0d0f0d0f0c1f171f0c171f0c0b170d0c170d170d171f0c170d170d0b,
    0x011f17170c0c170d170d]) (n := 45)
  decide +kernel

/-- 24 leaves below this path. -/
theorem tile1095 : Checked
    (route [4, 5, 3, 10, 0, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0b0c1f0f0a0d170f170b17080d170c170f080a0d1f171f0a0c270f0a0d0f1f0f080d170c1f0a0d09,
    0x012f0f1f1f0f0d0a]) (n := 45)
  decide +kernel

/-- 7 leaves below this path. -/
theorem tile1098 : Checked
    (route [10, 10, 0, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x010f0f091717170f1f0d0d0e0b0c]) (n := 45)
  decide +kernel

/-- 13 leaves below this path. -/
theorem tile1232 : Checked
    (route [13, 8, 9, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x011f1f17090b1f2f17091f1709080e2f4727080a17370e090b0d]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
