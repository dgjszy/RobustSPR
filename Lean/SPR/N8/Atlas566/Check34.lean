import SPR.N8.Atlas566.Check27

/-!
# Kernel checks for 978 leaves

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

/-- 63 leaves below this path. -/
theorem tile0073 : Checked
    (route [13, 3, 0, 8, 4, 12, 11, 10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c0f0d0a09080f0f0d0f170f0d0f0d0f0a0d170c0f0f0a170f0a0f0d0f0a0d170c0908170c0b0e,
    0x0d0d170c0f0f0f0c0d0f0c0f0d0a0f0f0f0c080f0f080f0c0f0a0f0d0f0a0f0d0d170c0f170f0c08,
    0x170f090f0c0f0f080f0d0a170b08170c0f0f0f170c0d0c0f0d0f0f0f0c0d0f0f0f0c080f0d0f0a0f,
    0x010f0f090f0d]) (n := 45)
  decide +kernel

/-- 10 leaves below this path. -/
theorem tile0142 : Checked
    (route [4, 12, 10, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011717170a0b0f0c170f0b170c0f0c0917080f0c]) (n := 45)
  decide +kernel

/-- 62 leaves below this path. -/
theorem tile0249 : Checked
    (route [9, 3, 13, 5, 3, 4, 11, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c1f0917170a1f0f0f0c170f0c0a0b0c1f170f0c0c081f171f0f0f0c0a0b0c170f0f0a0c08090e09,
    0x170c0a170f0c170f0c0a090c0b17171f0a0c1f170f0d0a17170f0c0f0f080f0c0a0e0c0b080e170f,
    0x17170f0c0a170c0f0f0c080b170f09170f0f0c0a17170a090c171f170f0d0a171f0a090d170f0c1f,
    0x01170f0c]) (n := 45)
  decide +kernel

/-- 36 leaves below this path. -/
theorem tile0262 : Checked
    (route [10, 12, 4, 7, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1f170c0c0e0f170f0c08170d0a0b0c0b1717170f0d0a0f0f0c17170c0f0f080f09170c0a0b0c0b09,
    0x010f0f0c1f0f1f0c17170d0a0b0f0f0c0f0f0c0f0d0a0f0f080f0c0f0f081709]) (n := 45)
  decide +kernel

/-- 52 leaves below this path. -/
theorem tile0299 : Checked
    (route [1, 10, 5, 13, 0, 2, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c080e0f0d0d09170f0f0c0e170f080917170f0c0e170f080b1717170c0e09170d0d170c0b0e170c,
    0x171f080f0c0a0f1f1f0b0e0f0c080f0d0d0f0f0c1708170c0f0f0b0f0c171f170c0a170c170f0c0f,
    0x01170f09170b170c1f170b170c0f0f0b0f0c080f0f0c170c]) (n := 45)
  decide +kernel

/-- 19 leaves below this path. -/
theorem tile0348 : Checked
    (route [4, 9, 12, 4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01171f1f08170b0e170c0f0f0f0f17090d080d17170c170b170e2f170b170e090d1f0c0e170b]) (n := 45)
  decide +kernel

/-- 62 leaves below this path. -/
theorem tile0421 : Checked
    (route [12, 1, 9, 7, 11, 13, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0b090c1f170f0c0c170b27090b171f09170a0f0d0d0d17171f170b170d0d170c0e170b0f0c0c0a0b,
    0x170b0f0c0c0f1f1f170f09080c0d0f17081717080b2f09170f0c1f091f170c1f080b0f0f090f0f0c,
    0x0c1f0917170a0f0f0a090c0b17170a170c171f0a090c17170c272f0c2f0b171f0c090d170f0b1709,
    0x011f1717]) (n := 45)
  decide +kernel

/-- 62 leaves below this path. -/
theorem tile0442 : Checked
    (route [10, 11, 6, 8, 9, 2, 3, 8, 10, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0e170c0f0f0f08080f0d0a0b1f0c17170a170f0f0a0f0f0d0a0e170c0b170c090c0817170c0f0c0d,
    0x0a0d0c17270f0a0d17170a170f0d170f0d0c1f0f0d0a0b0c091f170c170f0d0a0f0f0f0d0f0f0d08,
    0x090f0d0f0a0d0f0f170f0c090f0a0d270d0c171f0f0a0f0a0d0f0f1709081717170c080f0a0f0d0f,
    0x01170f17]) (n := 45)
  decide +kernel

/-- 35 leaves below this path. -/
theorem tile0458 : Checked
    (route [10, 1, 9, 0, 10, 1, 2, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x17090f0f171f0f0c0c08170a0d1717090f0d0f0a0d0b0c1f0f0c0d170f0b0f0c0f0c0f0d0f0c0c0e,
    0x011717170c170f0c0c0b0f0c0f0d0f17090f171f0c080f0d0f0a0d0f0f0c]) (n := 45)
  decide +kernel

/-- 7 leaves below this path. -/
theorem tile0478 : Checked
    (route [4, 0, 9, 3, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01172f1f0f09170b0f0f0c0c0e0e]) (n := 45)
  decide +kernel

/-- 12 leaves below this path. -/
theorem tile0500 : Checked
    (route [4, 3, 6, 7, 1, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f170d0f0c1f170d170c0f0f0c0c1f0f0d0f0f0c0c0a0e]) (n := 45)
  decide +kernel

/-- 62 leaves below this path. -/
theorem tile0521 : Checked
    (route [11, 6, 8, 12, 4, 3, 9, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f17170c0a0f170f0c08170d0a271f170c08170f0c0e091f2708270e0b0c0b27170b170d170a0d0d,
    0x0a0b0c1717080f1f0a17170c0f0f0f0c08170d0a0b0c091f0f0f17170b080f0f0f0c080908170d0a,
    0x1f17170f1f09170f170c090b0d0c080d080d0f1717080b170f0f080a170f0f080c0f0f0f0c08170d,
    0x010f0f17]) (n := 45)
  decide +kernel

/-- 80 leaves below this path. -/
theorem tile0522 : Checked
    (route [0, 13, 8, 12, 4, 3, 9, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1f0f0b0a091f0f090b0f170f0c170b08270c0f0f0c0f0f0c170b081f0c091f0d0a0e1f0d0d1f0c0b,
    0x0e0a0f0f0f080f0f0c170f0c0f0f09170f0f09170b0d0c0e080d0d1f0f09170b170c1717170c0a0f,
    0x1f0f0d0f0c0f0f0f0f0f080c081f0c0d0f170c0f0f0f0c080f0f0f08170c0e0c0b2f0c170d0f0d0d,
    0x01270f0c0f0f0f0f080c0f0f0b0c0d0f170c270f0f170c0f0f08090e0c0b0f170b0f0c0c270d0d0e]) (n := 45)
  decide +kernel

/-- 48 leaves below this path. -/
theorem tile0586 : Checked
    (route [12, 7, 1, 11, 9, 13, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f090c0d2f0c0f0f170c0f1f09170a0d0d1f0c0a2717091717090a1f0c1f0d1f0f0d0f0d0a0d0b,
    0x090c170f090a0f0f090f0a0f0c0d0d0b0f0f0f080f0f09090d170c17170f0c090f0a0f0d0d0c0f17,
    0x01170f09170f17090c0f0f090f0f0a17]) (n := 45)
  decide +kernel

/-- 69 leaves below this path. -/
theorem tile0617 : Checked
    (route [0, 8, 6, 4, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f0c170f0c0b0b090d171f0b171f0b0f0f0c0c0e0c170f170b09170a17170f0f0c0c0e0c0a0e0a,
    0x0c0e0c0e0a0b0f170a1f1f0f170b090d0f0a0d0f0f0a0c1f170b170c171f0b1f0a1f0c170f0c081f,
    0x0c0c0e0c170f0f0a1f0b0d0f170f0f0c0c0e0c09170f170f0f0c0c0e0c1f0f0c2f17091f1f0f0f0c,
    0x0117170c171f1f1f0b1f0c0e0d0a171f0f17]) (n := 45)
  decide +kernel

/-- 19 leaves below this path. -/
theorem tile0797 : Checked
    (route [13, 3, 9, 4, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x01170f090f0c171717090e170c0f170b0f0c091f1f090b0f0f0b0f0c17092f0b081717080c0d]) (n := 45)
  decide +kernel

/-- 40 leaves below this path. -/
theorem tile0809 : Checked
    (route [1, 10, 9, 4, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x090d0f170d0f1f170c0e0d1717170b1f0a0d1f0c1f17090f0f170c0a0b270f170c17090b0c0e0d08,
    0x0117170f0f0c170c0e0d1f170f170c0e0a170f0f0c0a0f0f0f0a0e0c080f0f0a0f0c1f170f0e0c0e]) (n := 45)
  decide +kernel

/-- 34 leaves below this path. -/
theorem tile0901 : Checked
    (route [7, 5, 4, 8, 3, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0c270b0d17270c170e171f082f091f0e090e1f170d1f17170e170f0c08090d1717270d09170e0e0a,
    0x0117170c0f0f0d0a1f17170c0a091f1f090d27170f090927170f0909]) (n := 45)
  decide +kernel

/-- 56 leaves below this path. -/
theorem tile0914 : Checked
    (route [7, 4, 11, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x1f091f170f0e090a0c0b270f1f0a170b0c27091f170a17170b091717080f170d170d090c0a0b0a09,
    0x0d0b170f17170a0b090f0a0f0f0f17080f0e0b090f0a0c0a271f0f090b170f0f090f0f090a170f0e,
    0x010f170f0f0f080a1f090d0b0f0f17090d1f17090f170a170917170a27090c0a]) (n := 45)
  decide +kernel

/-- 17 leaves below this path. -/
theorem tile0993 : Checked
    (route [1, 10, 1, 9]) := by
  apply checked (s := stream [
    0x01171f170f0c0c0f170c090e171f0a1717170f0d0c0a17091f270f0f0a0c0e0c0e0b]) (n := 45)
  decide +kernel

/-- 31 leaves below this path. -/
theorem tile1205 : Checked
    (route [1, 11, 1, 6, 9, 7, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x1f270c0e0c17170f170b0d0a17170d0c0d08171f0c1f17170d0c170b1f170b170c170b270d0c0a0b,
    0x01171f170d0c1f17170c0c1f17090f0f0b0c0d0a271f]) (n := 45)
  decide +kernel

/-- 72 leaves below this path. -/
theorem tile1225 : Checked
    (route [13, 4, 7, 6, 8, 2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0c170f0f0b091f0c0817170f0c1709170f09080b170f0b17091f1f090a2f1f09170b080b090a0d0d,
    0x170b27170b090b08170f0f081709170f09080b2f1f0817170809170f090f090b0b090f0f17080917,
    0x090c0d17170f0c1f090b1f17090b0f0f0f0c17090b1f17090b0e0f0f0f08170c170f0c090b1f170c,
    0x01170f0f090f0f0d0a170f09170a0d0d1717091727090f17]) (n := 45)
  decide +kernel

/-- 30 leaves below this path. -/
theorem tile1313 : Checked
    (route [9, 6, 0, 1, 7, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x091717090f17170f0f0c0c0e0e0c0a080f0f09170f170f0f0c0c0e0c170f170f0f0c0c0e0c080a09,
    0x010f0f0f0f170c0c0e171f170908090a0f0f0817]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
