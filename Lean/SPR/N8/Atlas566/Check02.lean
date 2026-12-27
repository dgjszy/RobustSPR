import SPR.N8.Atlas566.Route

/-!
# Kernel checks for 982 leaves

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
theorem tile0032 : Checked
    (route [13, 9, 3, 8, 10, 1, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170c170f0c1f0f0c0b170f0c17170d1f090f0c0b0a0f0c0b0f0f0c17170f0c0a0f0c0b091f0d0f0c,
    0x0117170c]) (n := 45)
  decide +kernel

/-- 77 leaves below this path. -/
theorem tile0190 : Checked
    (route [3, 7, 8, 4, 12, 6, 3, 2, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x080817170c0b170c090e0f0f0f0c080f0f0a0f0f0c0b0917170c170b0c0e0f0d0d0a1f170a170c0c,
    0x170a1f0c0e1f0c0b0d090f0f0f1f0c0d08170f09170b0f0c0f0f0f0f0b0f0a0d081f0c0f0f080f0f,
    0x0b1727170c0e171f0e0b0c0d0f0f170c081f0f0f0c0a17170c080f0f080f0c0c0f170f08170c0e17,
    0x010f0f170c0d0f0f0f0c0f0a0d0f0f080f0f0c0a0817171708170c0e1f0f0e270c0e]) (n := 45)
  decide +kernel

/-- 21 leaves below this path. -/
theorem tile0204 : Checked
    (route [4, 7, 8, 6, 4, 12, 3, 9, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c170f0c0f0c0b170f0c0f0f080f0c0f0c0b0a0f17170a170b0d171708170b2f170b0a0d170c0b,
    0x010f]) (n := 45)
  decide +kernel

/-- 39 leaves below this path. -/
theorem tile0248 : Checked
    (route [2, 3, 13, 5, 3, 4, 11, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x080f170f0f08170a0c0d0f0f0c0f0f0c0a080f170c0f0f0f0c170a0d170f0c080b09090e0f17080d,
    0x010f0f0c0f0f0c0a0f0f0a1709090f0f0f0f0f090c0f0a080d171f0a170f170a17170a0b0e0c]) (n := 45)
  decide +kernel

/-- 2 leaves below this path. -/
theorem tile0252 : Checked
    (route [10, 4, 11, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f0f09]) (n := 45)
  decide +kernel

/-- 50 leaves below this path. -/
theorem tile0279 : Checked
    (route [6, 5, 3, 4, 11, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x08090d17170b0f0f081f0b0f170a17170c0b090d0c0b170f0f08090f170f0f090b080c0f0d0a090c,
    0x0f0f0f08090f0f091f170f0b17170b090d0b0c0f0f0f0f090c080f0d0a271f091f0f170b170f0f08,
    0x010f0f0f0f090a0c0f170a0f17090f0f0d0a0c09]) (n := 45)
  decide +kernel

/-- 40 leaves below this path. -/
theorem tile0375 : Checked
    (route [11, 3, 8, 7, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0c0f0f0a0f0d170d0f0f0b170e1f0c1f0f0e0f0c080d170f0d170d0c170f0f080f0c0d1f0c0a0d,
    0x011f171f0a0c17171f0c1f1f170927080c0f0f0d27081f170f090f0a0d17170f0d27090b080c0a0b]) (n := 45)
  decide +kernel

/-- 74 leaves below this path. -/
theorem tile0385 : Checked
    (route [2, 8, 3, 6, 5, 13, 12, 4, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f090f0d0a080f0f080f09170f080b0f0f08170c0f0d0a0c0d0e081717170b170c17080e170c0c,
    0x0c170d0d0f0f0c0f170d0a170c170f0f080c170f0c17080c0f0f080f0f090c0f170f0c080d0f170c,
    0x0f0f080f0f0817080c0f0f080f0f0817080c0f0d0a17170b170c17170c1f170c09171709170c0b0e,
    0x010f0f0f080f0f080f0f08090c0d0f0f0b1f170c0f0f08170c090e0c]) (n := 45)
  decide +kernel

/-- 66 leaves below this path. -/
theorem tile0413 : Checked
    (route [10, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x09170c0a0f0f090f0a0f0d0c17170c170f090d0f0f0f080c0f0a0f0d0f0d0c17170d0f0c0a080d0b,
    0x0a0c090c1f0f09170f170c1f0f0f0817080c0a0b0f0f0f0a0c090c080c0f0f081f0c1f170c091717,
    0x0b0c17170f080c0f1f0c17090f170c170f0f080c0f0f0817081717170c0f0f08090e0c0a0b170f1f,
    0x010f1f0c0f170f0d0f0f0d08]) (n := 45)
  decide +kernel

/-- 4 leaves below this path. -/
theorem tile0438 : Checked
    (route [4, 6, 8, 9, 2, 3, 8, 10, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f270f0f0c0c0e]) (n := 45)
  decide +kernel

/-- 38 leaves below this path. -/
theorem tile0537 : Checked
    (route [1, 11, 3, 9, 11, 6, 7, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c170f170a0c08170f0c0f0b0f170c0f0d0d170f170b17080d0c0a1f0f0d0f0f081709270b0c0e0d,
    0x010f0f0f170b0d081f1717091f0b1f0d0c170f0b270d17170d170d0c0a0d1f170f090f0b]) (n := 45)
  decide +kernel

/-- 66 leaves below this path. -/
theorem tile0546 : Checked
    (route [4, 1, 11, 10, 2, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0f0f0c0f0d0a0b0e0c080d170f0d1f0f170f0c0b09170a170d08170d170a0d1f0f0c170f0c080d,
    0x0b0f0f0f0f0f0c09080c0f0f0f0c0f0a0f0a0d090f170c0f0f0c0f170d1f0f0c170b090817170a0a,
    0x090f0f0c17171f0c1f0a0b09080f0a0d170f090f0f170c080f1f170a0b090e170f2708170c170b0e,
    0x011f0f0f0f0d0d0f17090f0f]) (n := 45)
  decide +kernel

/-- 10 leaves below this path. -/
theorem tile0549 : Checked
    (route [3, 4, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0117170d270f0c170f0c27170c090d170f0c0c0e]) (n := 45)
  decide +kernel

/-- 58 leaves below this path. -/
theorem tile0571 : Checked
    (route [8, 7, 10, 11, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0b0f0f0e0f0c080d0c170f0e0f0f09170c0f0f090f0c080f0f08170c0e0d0f1f17090d0c0a0d0b,
    0x090f0f080c1f170c17170c091f0f091f0c080b0d0f0f09170f0f090c1f1f0c080d0e1f17170f0e17,
    0x010f0f170c0f0f080a0b1f170f0a0d0c0f170f0f0d0c0f170d170c0d0d1f170c0f0f0817]) (n := 45)
  decide +kernel

/-- 26 leaves below this path. -/
theorem tile0830 : Checked
    (route [11, 11, 11, 9, 0, 6, 8, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170f0f09170f0f0f080a1f090c170b0d0a091f0f0f170d170d0d0c171f17170f090c0f0d0d0a090e,
    0x011f271f1717170e080a0c0d]) (n := 45)
  decide +kernel

/-- 36 leaves below this path. -/
theorem tile0862 : Checked
    (route [1, 0, 9, 1, 4, 7, 8, 2, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0f0f0a0d0c1f0f170f0d0d170d0c09170f170f0d0a0c1709170b0b170f0b0f0f0d0d0f170c0d0a0b,
    0x012f1709171717090f170c0d1f0a0d17170f0d0c0d0b170f0b170d0f170f0d0d]) (n := 45)
  decide +kernel

/-- 11 leaves below this path. -/
theorem tile0872 : Checked
    (route [12, 4, 0, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x010f1f0f0f0f09090a0d1f1f170f170f090b090a0d0c]) (n := 45)
  decide +kernel

/-- 34 leaves below this path. -/
theorem tile0903 : Checked
    (route [0, 5, 11, 8, 3, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0c2f170f0d0c081f1f0a17170d1f0b0c171f0a17170d1f0b0c080917170c2f1717080c091f0e0e0a,
    0x014f1f1f0a170b1f270a08171708170e0e0c1f1f17091f0b0c092727]) (n := 45)
  decide +kernel

/-- 79 leaves below this path. -/
theorem tile0982 : Checked
    (route [8, 0, 8, 7, 4, 11, 2]) := by
  apply checked (s := stream [
    0x090d080e0f170d171f0f0f0e1f170f0e0e08090d0e0a0c0908171f0f0f0f17080c0e08170a090a0c,
    0x0d0f0f0a0f170a0d090817170f17170e0c090d0f170d0f17170e0c170f0f0f0d0c0a1717170d0c0e,
    0x0f0f170e080c0f0f170a0917170a0f0f0c0f0f0f090a0f0b090d080f17170e080a0f0f170d090f0f,
    0x010f170d0f17171f0f17090c0d1f0a090f0a0c080f0f170c1717170f17170e0c090d0e0c0917]) (n := 45)
  decide +kernel

/-- 54 leaves below this path. -/
theorem tile1070 : Checked
    (route [1, 7, 11, 3, 10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170f0f080a080b0f0f0c1f080917170c170f0c27090b0f0f0c170f0c0f0f08090b080c0e0a0d0c0b,
    0x0f0f080c0a0d2f1f1708170f081717080f0f08090b0c0e0f0f0f0c0f170d0f08170c0b0e1f171f0c,
    0x011717170f080c0c171f0c1717170d0c17170f0d0c080a0f0f170c17]) (n := 45)
  decide +kernel

/-- 82 leaves below this path. -/
theorem tile1071 : Checked
    (route [4, 5, 3, 8, 7, 11, 3, 10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170e0b0f0f08170f080b170d170a0f0d0d170f080f0f0808171708170f08170a0f0d0d0b090c0e0a,
    0x0b080e1f171f0c0b1717170c0b170a0f0d0d17170817170c0f0f081f0a0f0d0d0b09170f08170f08,
    0x0c0e1f0f0c0f0f0817170f0a0d0b1f0c0f0f0c170f0c0f0c0b09170f0c0f170f170a0f0d0d0e0f0c,
    0x0c1f0f0c17080b0e1717081f1708170f08090b0f0f0817170c0b17170f080b0817170b0f170b0809,
    0x0117170f]) (n := 45)
  decide +kernel

/-- 13 leaves below this path. -/
theorem tile1122 : Checked
    (route [1, 6, 4, 3, 2, 1, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0117171708170b17090a271f0d0d2f0c1f0b0f170f0f0c0c0e0c]) (n := 45)
  decide +kernel

/-- 53 leaves below this path. -/
theorem tile1210 : Checked
    (route [9, 0, 11, 8, 6, 9, 7, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0d370d470d0c17171f0e0b171f0d0c1f171717170c0d0d0a2f090b1717270c0e1f170c0b2f0d0c09,
    0x171f0b0c2f1f08170c0f1717080a170c0917170c270817170c090b0b0d0d0f1f170f171f080d0e0c,
    0x01170f170c170b0d0f170e170c170b270f0f081717081f090b0e]) (n := 45)
  decide +kernel

/-- 27 leaves below this path. -/
theorem tile1271 : Checked
    (route [4, 6, 7, 2, 8, 0, 1, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0c1f1708170c1f0f0c091f17081f0c0b1f170917170c0b090d170f090f1f0f090d170f0c0c0e0c0e,
    0x011717170817090d0f0c27170917]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
