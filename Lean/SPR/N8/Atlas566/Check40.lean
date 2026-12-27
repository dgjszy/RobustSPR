import SPR.N8.Atlas566.Check33

/-!
# Kernel checks for 972 leaves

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

/-- 28 leaves below this path. -/
theorem tile0093 : Checked
    (route [0, 8, 9, 11, 13, 8, 3, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c170c0f170c1717090f170c17170c170b090c0c0f0f0f090e170b170c17080f0b0f0c0c0f0d0d0e,
    0x010f0f0c0f0f0c090f0d0f0c0f171709]) (n := 45)
  decide +kernel

/-- 36 leaves below this path. -/
theorem tile0432 : Checked
    (route [9, 3, 1, 10, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c0a090f0f0b170f0b170c0a0f0c0f2f0c170f0f090c0c0e0f170c0f0c0f0f0c0f0f0c0c0e090b,
    0x0117170f0b0c0f0f0c0c0f1f0a170f0a0f1f0a0b0c0f0f0c0c0a170f0c17170b]) (n := 45)
  decide +kernel

/-- 54 leaves below this path. -/
theorem tile0507 : Checked
    (route [13, 7, 1, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0a0f0f0f0c0a0b0e0f0f0a170f0f0c0a0e09170f090c170f0817090f0c1f0a0f0c0a0d0b1f0f0d0c,
    0x0c1f172717090e0b170c0c0f0f1709170f0a0f0f0a090c0d1f0f090f0c0c27170d0d0a17170a1f17,
    0x010f0f0a0f0f0c0c0f0f09170a0d0f0f0f0b0f090a1f171f1f0d0a0b]) (n := 45)
  decide +kernel

/-- 7 leaves below this path. -/
theorem tile0572 : Checked
    (route [5, 4, 8, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f1f17080d170c0f1f0d170c08]) (n := 45)
  decide +kernel

/-- 18 leaves below this path. -/
theorem tile0629 : Checked
    (route [0, 8, 2, 6, 3, 1, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x010f170a170f0f0b0a0c17170c170f0c0a0c171f0917170c0d17170c0a170f0b0f0a0c0a]) (n := 45)
  decide +kernel

/-- 43 leaves below this path. -/
theorem tile0653 : Checked
    (route [2, 8, 7, 13, 11, 6, 8, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0b0f0a0b0c091f0f0e0f1f0e0c1f0a1f0f0e1f0f0a0f1f0e0b0c09080d170f0f0c1f080d0f0a0a,
    0x091727090c0d0f0f080f0e1f0f0f080e0c0f0f080a0f1f0c0f0e170f0f0f090e0b1f0a170f0f090e,
    0x01171f171f0c]) (n := 45)
  decide +kernel

/-- 15 leaves below this path. -/
theorem tile0668 : Checked
    (route [2, 0, 1, 2, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x010f17090f0d0f0c1f0f0c0f0f0d0f0d1f0d091f0a171f0f0f0c0c0e0c0e]) (n := 45)
  decide +kernel

/-- 76 leaves below this path. -/
theorem tile0737 : Checked
    (route [7, 10, 1, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170d170f0b170e0d0c0a0b0f0f0d0f0f08170a0d0f170f0c0d0f170c1f0d171f0e170a0c0d0b0a09,
    0x170f0f0d0c0f1f0c0d1f17091f17090e0c0f170c170e17170e0c0a0b0d0a171717090a170f0b1f0f,
    0x1f090a0d0d171f0a0f170a09270f0f090f170c0f0b0d0a0b0e0c0f0f170d170c0d170f0a0f0f0809,
    0x011f170f09172f0a170e0b0a17270d17170e0f0b270c170f09170b0f0f080f08]) (n := 45)
  decide +kernel

/-- 39 leaves below this path. -/
theorem tile0749 : Checked
    (route [6, 5, 4, 9, 7, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x090c0a081f0f0e170d0f0f0a17091f0f090e0c170f170c0a1709270e1f0b0b0f0f080f09170b0d09,
    0x011717091f1f090c0f0f0f08081f0f0e0c0a271709170f0b0f0f0b090c1f0f0f0b09170f170b]) (n := 45)
  decide +kernel

/-- 35 leaves below this path. -/
theorem tile0760 : Checked
    (route [2, 8, 7, 13, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c0f0f0f0d0c1717080c0f0f170d0c170f0b0c080e1717170c0e1f0c0a091717080f0c0c0d0e0f0c,
    0x0117170d170c170f27090f0c0d0f0c1f170f0f080c170c1717080a0e1f17]) (n := 45)
  decide +kernel

/-- 51 leaves below this path. -/
theorem tile0817 : Checked
    (route [2, 0, 13, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0d0e0f0f0b27170f090f0a0f0f090917170f0f0b090d0f0f080c0f0f0817080a0b0e0d0c1f0f0b0c,
    0x170d0c0f270a090e270f1f0a091f0f170c17170c080d0f0f080a170f090f0a0f17170a0a0b090e0c,
    0x0117170d17170c0d171f0d1f2709170c0d1f1f09171f]) (n := 45)
  decide +kernel

/-- 71 leaves below this path. -/
theorem tile0847 : Checked
    (route [7, 2, 0, 0, 8, 2, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x080b0f0f0f081709081f0f0b0f0f090f0b090c0e0c0d0f0f080f090b090f0d0c171f0c0f0d0a0b09,
    0x09171f0d0f0f0f0a0f0b0f0e0c09170f170f0f0f0c080f0b0c0d0817171f0f0908170f0f09080f0f,
    0x170f0f0d0c080b0f0a0d0f0d0c17170a0f17170a0c170f0f090c17171717090c0f0a0d0b0f0d0c0b,
    0x011f0f170d0f2f080f0d0c0917270c0f0f0c0d171717]) (n := 45)
  decide +kernel

/-- 68 leaves below this path. -/
theorem tile0853 : Checked
    (route [7, 8, 9, 0, 0, 8, 2, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0a270f0d0f0d0f0a0d090c0f170c0f0d272f0f0d1f0f0d08090c08170f0d0f17080f0d0c0a0b090c,
    0x1f27170a0c0f0f09171f1f0a0b0c0f0f09270f0a0c0f0d170d0f0a0d171f0c0f0d17170a0f0d171f,
    0x0c17090f0d0d1f0a0b1f0f0f0a0c0f17170f0f0d0c0b0b171f0917170908170a170e0b170a0d0c09,
    0x010f170c170c0f0f1f1f0a0b0b171717]) (n := 45)
  decide +kernel

/-- 9 leaves below this path. -/
theorem tile0939 : Checked
    (route [3, 3, 1, 0, 8, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x011f0f09170c0f0a170f090f0a170c08170b]) (n := 45)
  decide +kernel

/-- 64 leaves below this path. -/
theorem tile0940 : Checked
    (route [4, 10, 3, 1, 0, 8, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0f0d0f0d0f0a0a0f0f0d0f0f0b0f0d0c0f0f0b170d090f0f0c0f0d0f0a0a170f0a170c0f0d0b0908,
    0x0f0f0a0f0b0d09170d1f0d0f0a0a0f1f0a170d0f0f0f0d0a0f0d0c170f0d170f0b0f0d0c091f0b0f,
    0x0d0c0f1f0f0b0a0f170a170a0d09170f170a0a0d171f17170a170d0d1f0d0a090f270a0f090b0f0f,
    0x011f0f0f0a0d1f1f]) (n := 45)
  decide +kernel

/-- 48 leaves below this path. -/
theorem tile1022 : Checked
    (route [6, 4, 8, 9, 6, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f0c0c0a0a0b09171f090d170f0b170d0f0c0c1f17170d270b170c0b0f0817170f0c0b09170c080d,
    0x0c1f0c173f0c1717270b0a170c0c2f170f0c0f0c0c171f0c0b0b0b1f170c17170c1f1f0c171f0c27,
    0x011f1f091f0f1f0b0917080c170c0f17]) (n := 45)
  decide +kernel

/-- 18 leaves below this path. -/
theorem tile1072 : Checked
    (route [11, 5, 3, 8, 7, 11, 3, 10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x01171f0c2f081f1709170f0d1f170f0d0a170f0d090b0c17170917170f0d0a27090c080a]) (n := 45)
  decide +kernel

/-- 74 leaves below this path. -/
theorem tile1135 : Checked
    (route [6, 8, 7, 8, 10, 2, 1, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0c0f0c170d0f0c17170b170c0f0c0f170d0d0f0f0c0c1f1f0b170c0f0c0f0f0d0d0f0f0c0c080e0c,
    0x0d0d170f0f0c0c0f0f0f090f0d0d271f090c0b080e0c1f170c171f0a170c1f0f0c080d0d0c0b1f0f,
    0x0b17090f0f0b080d0d0c0a17170f170c081f0d0d170f0f0c170f0c170f0c080b0e0f170f0d0f0a0f,
    0x010f0f1717080a0b0f170c171f17080d0d0c17170b2f1f0f0f0b0f0f]) (n := 45)
  decide +kernel

/-- 30 leaves below this path. -/
theorem tile1161 : Checked
    (route [4, 9, 3, 12, 0, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170c17170c0e2f0b170d0d0e1f0f0f1708170c0d1f170e1f0b1f0c170d0d0e171f170c0e0b091f0c,
    0x0137170b0f0f0f17170c170b080d0d171f08170b]) (n := 45)
  decide +kernel

/-- 57 leaves below this path. -/
theorem tile1196 : Checked
    (route [5, 12, 11, 1, 6, 2, 7, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x1f0b170d0817170b170d171f0b170d170d080927170d0f0f09170d0f170b0c271f09270d080e0a0c,
    0x0d170f0d0c170f0d17170d170b0b0917170f0c0b0f17170c0b091717091f0c0d080a170f0c1f0b17,
    0x010f0f08270c270d1f1f08270d270b0b0f0f0a0f0d1f0b0f0f0c1f0b1f0d08091717]) (n := 45)
  decide +kernel

/-- 14 leaves below this path. -/
theorem tile1252 : Checked
    (route [11, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0117171f0f1f0a1f090c0d0a1f09170f0f08173f1f090a0d1f090a08]) (n := 45)
  decide +kernel

/-- 75 leaves below this path. -/
theorem tile1259 : Checked
    (route [6, 8, 2, 7, 4, 8, 9, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0909170c17170d170927170d0c17170f0c0c1f170c0d081f1f170d0c09171f170f0c0c0e0c0e0a0b,
    0x090f090f090f0c17170d17170d0817090f091717170f0c0c0e0c0e271708270b1f17080d171f0c17,
    0x08090f0f0c170d0f0c0f170f0c0c37170c0d170f0c0c0e2f0f0c1f270d170f0c0c0e0908170f0817,
    0x010f0f090f0f080f0f080f090f0f0809080f0f080f0909080f0f0f080f09]) (n := 45)
  decide +kernel

/-- 42 leaves below this path. -/
theorem tile1301 : Checked
    (route [7, 11, 6, 8, 9, 0, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x09171708171708090e1f170f09171709080d0c0d0a1f17090f170d171717090d0f0f080c0d0a0c09,
    0x1f2708171f08090f1709171f0908171f080c0a0d1f0f0f08170c0d0c0f17270e0a17090f1f0d1717,
    0x010f170d]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
