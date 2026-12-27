import SPR.N8.Atlas566.Check07

/-!
# Kernel checks for 944 leaves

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

/-- 77 leaves below this path. -/
theorem tile0081 : Checked
    (route [10, 1, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0b0f0f0b170f0f0c0f0d0b0a0c091f170a170b0f0c0f0c0c0e0b0f0f0c1f17170a0c170f0c0c0b09,
    0x0f0c170f0c1709170c0b0a17170c0f0f0f0c0f0d0a0b0f170f0c0b0f0a0f0d0f0a0a0f0d0d0c0f17,
    0x0a0d17170c091f0f090f0a0f0d0a0d170c0f170f0d0a17170b1f170f0d1f0f0d0a0b0a0c17170c0f,
    0x0117170c17170c0a0f0f0a09170f0c0f0c0c17170c1709171f0a0c1f170f0c0c0f0f]) (n := 45)
  decide +kernel

/-- 65 leaves below this path. -/
theorem tile0117 : Checked
    (route [1, 12, 12, 2, 5, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x090f1f0e0f08170c170f0c0b0b1f0f080f0b0c1f0f0c0f0f0b0f0c0b1f0f0c09170f0c0b1f0c090c,
    0x0c0c0e1f0f0c0f0f0c1f0c0e0b170f0b170c081f170f0d0a0f0f0a0c170f080f0d0f0c0b1f0f0b08,
    0x0f0d0b27170f0d0b0927170d0b1f1f17090c0e17270c2f092f0b090c170f0b0f0c171f0c0f0f0a17,
    0x01171f0c27090f1f0c27]) (n := 45)
  decide +kernel

/-- 25 leaves below this path. -/
theorem tile0208 : Checked
    (route [10, 9, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c1f0f0c0d0d0f170c171f0c0f0d0f0d0d0c0b0e17170c17170c0f0f0f0c1f0d0d1f1f0c0c0b0e09,
    0x011f170c1f170c171717]) (n := 45)
  decide +kernel

/-- 8 leaves below this path. -/
theorem tile0214 : Checked
    (route [5, 0, 11, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01170f091f0c170d170a0f0d1f0d170a]) (n := 45)
  decide +kernel

/-- 1 leaves below this path. -/
theorem tile0234 : Checked
    (route [4, 4, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0117]) (n := 45)
  decide +kernel

/-- 23 leaves below this path. -/
theorem tile0245 : Checked
    (route [13, 13, 3, 4, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f080f0c0a0d170c170f0f0c0a0f0c170f0f0c0a091717091708170c170f0d1708170c0a0f0c0b0d,
    0x010f170f090f]) (n := 45)
  decide +kernel

/-- 23 leaves below this path. -/
theorem tile0340 : Checked
    (route [12, 9, 11, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1f0c090d0f27081f1f08171717090a17082f27090e0c1f2f1f080a0b3727370e0c371f090b090d0c,
    0x011f17270c17]) (n := 45)
  decide +kernel

/-- 65 leaves below this path. -/
theorem tile0407 : Checked
    (route [9, 8, 3, 13, 5, 11, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0a0f0d0d0f0f08170c170f0c09171708170c0b0f0f08170c27170c0b170f0a0d170a0f0d0d0c080e,
    0x0f0b08170a0c170d0f0d0f0a0d170f0f170c08170f0f0c1f080b090d1f170917170c170d27090b1f,
    0x08170c0f0d0f0d0f0a0d170f0f090a170c1f170c170a0f0d0d080f0f0f0f0f170c0d080c0d1f1717,
    0x010f170f17080c0d0f0f]) (n := 45)
  decide +kernel

/-- 43 leaves below this path. -/
theorem tile0503 : Checked
    (route [1, 12, 4, 9, 11, 3, 6, 7, 1, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f0808170f09270b0f0d0d0e1f0c0c170f170f0f090f0b080d17170a170d0f0d0d0a171f0a0c0b,
    0x0a170f170a0b0c0e17170f0d170f0d080a0f0f0f08080f170c0f0f0f0c08170d0b170d0d0c0e1f0f,
    0x011f0f170f0d]) (n := 45)
  decide +kernel

/-- 67 leaves below this path. -/
theorem tile0511 : Checked
    (route [10, 1, 12, 4, 3, 2, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0d0f0a0d0f170c0f0d1f170b170f0d0a170c080f0f0f0a080f0f080f0d0f0d0f0a0d1f0c090c0e,
    0x0d0c170f0c0f0d0a0b270c090e080f0f0f170f0f0f0f0a090d0c080d080f170f0f0c0c170a08170d,
    0x0f0d0a0f0c0f170c1f0f0d0f0f080f0c0c0b170c0f0f0f0c080f0c0f0d0a0f0f0c170d0f0f0a0f0f,
    0x010f0f0f09270c0d1717090d1717]) (n := 45)
  decide +kernel

/-- 49 leaves below this path. -/
theorem tile0566 : Checked
    (route [0, 9, 3, 11, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1f2717170f0d0c17170d0b171f0f0d0a09270b0c0d27170f09170c0d0f170c0b0d273f270d0c0e09,
    0x170c0f0b0d0d17170c171f170c0a2f09170b1f0c0d0d2f1f09170b0f171f0d170d0d171f0d0d0c0e,
    0x011f1f1f1717170a0d08170f09170b0b0c1f]) (n := 45)
  decide +kernel

/-- 16 leaves below this path. -/
theorem tile0589 : Checked
    (route [4, 1, 2, 6, 7, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01270f0a0f0d170f0f0c0f0d08170d170f0c0d170f0c0c1f170a0f0f0c0c0b0e]) (n := 45)
  decide +kernel

/-- 43 leaves below this path. -/
theorem tile0660 : Checked
    (route [1, 3, 2, 3, 1, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f17090f0d0f0d0a1f1f0f0a0a0b171f0f0d0a091f17090f0c0c0f0f0c0d0f0f0f0f0a0c0e0c0e0a,
    0x170c0f0c170f17170b0c0a271f0f0d0d0c0f170f0f0c0c0e0c0e171f0b170c0f0c0f0c0f0d0f170c,
    0x012f0f1f0d0d]) (n := 45)
  decide +kernel

/-- 25 leaves below this path. -/
theorem tile0673 : Checked
    (route [2, 6, 7, 8, 2, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f0c0c0e0c0f0f080f0f0809170a170f170817090e0f0f080a0c0f170f0a0f0f0f090c0c0e0c0b,
    0x01170f0917170c0c0f0f]) (n := 45)
  decide +kernel

/-- 47 leaves below this path. -/
theorem tile0704 : Checked
    (route [7, 6, 9, 3, 1, 2, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x090d0a1727090f0a1717170c170e0d0f1717170e090d0c17170c0a0e0c0f1f0f0c0f0f0c0c0e0c09,
    0x0f1f1f0f0f0c0c0e0e0c0f0f0f0c0d1f0f170a09170f090e17170f0a091727090e0c0d0f17171f0c,
    0x010f0f17170c090d0f0a17170c0c]) (n := 45)
  decide +kernel

/-- 48 leaves below this path. -/
theorem tile0721 : Checked
    (route [0, 8, 2, 4, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0a0b090f17091f08170c170f0f0909171709080f0f0f0c09170f0e080c0e1f1f170e1f0c0e0a0b0d,
    0x0f080f0e0e170f0c0c170f0f0c170e0e170f0c0c081f1709170f090f0f0c1708270c0e171f170c0e,
    0x01170f170c0d1f2f170e2f0c0e0d170f]) (n := 45)
  decide +kernel

/-- 53 leaves below this path. -/
theorem tile0746 : Checked
    (route [13, 11, 9, 0, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c0f17170d0a0f170f0b0a0c0f0f170f080a0c0d091717171f0c0a171f17090a08170b1f090a0b0d,
    0x090a0e170f091f0e170d0d0f1717090a0f170f090a080f0f0f080a1f09171f0c1f090e27170e0d0d,
    0x010f1709170f17080d170f0f0b0a09270b0d0f170f090a0f170f]) (n := 45)
  decide +kernel

/-- 29 leaves below this path. -/
theorem tile0795 : Checked
    (route [0, 6, 3, 9, 4, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0b170f0c170f0c0b0c1f170b1f0c090d1f170f090c0b270f0c0f170f0c17090d170f0f080c0c0e0c,
    0x011f0f09170c1f170c170f0c090f170c1709]) (n := 45)
  decide +kernel

/-- 9 leaves below this path. -/
theorem tile1069 : Checked
    (route [12, 0, 11, 3, 10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x01170f091f1f0f0f0c1f080a0f1f0a090b0c]) (n := 45)
  decide +kernel

/-- 52 leaves below this path. -/
theorem tile1119 : Checked
    (route [3, 8, 8, 2, 7, 8, 9, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f0f0c17080c1f2f170f08170c0c0c170d0d17170c1717170c170d0c170d0d0b1f0f0c0c0e0c0e0a,
    0x090b170c0c0e27170c170f0f0c1f271f17080d27170817090b0c0d0c17170f0d0f0d0d27080f0c17,
    0x011f0f0f170c0f090c0f170c171f0c170d0d170f080f090f]) (n := 45)
  decide +kernel

/-- 6 leaves below this path. -/
theorem tile1155 : Checked
    (route [10, 0, 8, 10, 12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x010f0f0c0f0f0c1f170c0c0c]) (n := 45)
  decide +kernel

/-- 65 leaves below this path. -/
theorem tile1159 : Checked
    (route [5, 13, 2, 3, 12, 0, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x27170c0b08171f08170d170a0d0f1708170d170c170b0b0c0e09171f1f09170c0e170b0f0c0c1f0d,
    0x0b1f170c0b171f0d17170f0d0c0917170d17170d090b17170d17090b170f170c0d1f170c17170c09,
    0x0f170c17170c090f170c1f0d0a0e080c172708170a0f0b0d171f17090a1f0f0c0c171f170d0a1f0c,
    0x010f270817170c1f0f0c]) (n := 45)
  decide +kernel

/-- 34 leaves below this path. -/
theorem tile1207 : Checked
    (route [4, 8, 6, 9, 7, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f0f090f0c0c0e1f270d0f0c37170f0c0c2f0f0f0c0c090f0f0c17170c170b0d1f0f0c0c0a0e080e,
    0x01171f0d0f0c170f0f090f0c0d0f0c170f0c0f0f0c0f0f0c091f0b0d]) (n := 45)
  decide +kernel

/-- 71 leaves below this path. -/
theorem tile1305 : Checked
    (route [11, 5, 11, 6, 2, 1, 7, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0b0f1f0a170b091f0f1709171709080d0c17170c1f170b090f0f08170e0f0f08170b090c0e0a0809,
    0x1f091f1f090e171f090f0f08170f0e090e0c0a1f0f091f0f0b0c1f0f09170f09170b0c0e171f080f,
    0x092727090e1717091f1f090e0c170f0f08091f17170c090e171f0f0e0e0c0a081f1f0c271f090e1f,
    0x011f170c1717170c0a090f0f170e09170f0c0c0a1717]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
