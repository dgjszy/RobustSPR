import SPR.N8.Atlas566.Route

/-!
# Kernel checks for 1011 leaves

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

/-- 93 leaves below this path. -/
theorem tile0010 : Checked
    (route [11, 1, 8, 11, 3, 9, 6, 8, 0, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0d0f0a0f0d0d0f170f0c170b0f0f0e0c170b0d0f0d0f0f080f0c0f0f0a0f0c09170b080f0b0c0a,
    0x0f09170f09170c170d0f0d0d0f0b0c080f0f0f0c0f0f0c0f0b0c0d0f0b170f0f090f0b080f0d0f0a,
    0x0f0d0f0a0f0d0f0d0d170b0c0f1f0c170f0f0c09170d0f0b0f0f090f0f0c0f0b0c0e0f0d0d0f0f08,
    0x0d0f0d0f0a0f0d0d170f0f0c0f0f080c0d0f0f0c0f0b0f0f0e0c090f0f0e0f0b0f0f0e0c170d0f0a,
    0x010f0f0f0f0809170f170c090f0b0c0d1f0f0f0c0f0b0c170a0f]) (n := 45)
  decide +kernel

/-- 12 leaves below this path. -/
theorem tile0038 : Checked
    (route [4, 12, 11, 6, 3, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f271f0e170b0e170c17170a170b170c09170b170c0f0b]) (n := 45)
  decide +kernel

/-- 24 leaves below this path. -/
theorem tile0083 : Checked
    (route [4, 11, 1, 3, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1f0b17170a0f08170c0f0f0a0b170f0a0f0b09170d0f0d0d170c0f0f0a0f0f0d0a170b0f0c09170b,
    0x010f0f0a0f090f0c]) (n := 45)
  decide +kernel

/-- 64 leaves below this path. -/
theorem tile0118 : Checked
    (route [6, 4, 8, 12, 12, 2, 5, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0f0c0b0f0f0a0f0b0f0f0c1f0c0e170f0c0b17081f170c1f0f0c0b17080f0f0e0f0c0b09170c08,
    0x0b1f170c170f0c0b1f170c170f0c0b0917170c0b090c171708170f0f0c0e09170b170c0c17170917,
    0x0c0f0e1f0b0c1f170b170f09170b170e0c17170c0f0f0c0b0b0917170c0f17080d0f0f0c0e170f0c,
    0x01170f0b170b1717]) (n := 45)
  decide +kernel

/-- 81 leaves below this path. -/
theorem tile0221 : Checked
    (route [2, 5, 11, 12, 0, 11, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0b090b0f0f090f170c090f0f090f0f09170b0c0f0f0c0b1717091f1f0f0a0d0c170f0d0b090c0e,
    0x17170d170f0d09170f0d0b0c0e0b08090f170d270f0f0c0f0d0a08170f0c0b17170d1f170d081717,
    0x0f0d0f0a0f0a0d27170f0d0a170f0d270f0f0b09170f0a0f0d0f0a0d0e0c27170c170f0d0b1f170d,
    0x270d170f0d170f0d0f0f0a0f0d080c17170f170c080d270f0a0f0d0f0a0d0b080f0f170d0d1f0f0d,
    0x010f]) (n := 45)
  decide +kernel

/-- 22 leaves below this path. -/
theorem tile0236 : Checked
    (route [1, 12, 11, 4, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170f0f0a1f0b170c0e17170a0f0c080f0c0b0f0f0f0a0f0c0b0f0c09172727080e170c170b0f0c0b,
    0x01170f0c]) (n := 45)
  decide +kernel

/-- 10 leaves below this path. -/
theorem tile0238 : Checked
    (route [5, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f170c170d170d0f0f090f0c0d1f0a270f0d0c]) (n := 45)
  decide +kernel

/-- 72 leaves below this path. -/
theorem tile0268 : Checked
    (route [4, 11, 6, 3, 4, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x17170b17170b170e0c0f0d0a1f170c171708170c17170c0b0d0f0f0c0e17170c170e0f0d0a0b0d09,
    0x0c170e0f0d0a0b0d0f0f0f0f0f17170b0f170f0b080a0d080d080d0f0f0c1f09171f0c17170c090b,
    0x170b170e17170b090c17170b1f170b170e0c0f0d0a17170c0f0f08170c170f0c0b0d0f0f0c0e1717,
    0x010f0f0f0f0f0f0f0a0f0b090c0d0d080f0f0b0f170b0917]) (n := 45)
  decide +kernel

/-- 4 leaves below this path. -/
theorem tile0278 : Checked
    (route [10, 10, 4, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f170a0f090c]) (n := 45)
  decide +kernel

/-- 4 leaves below this path. -/
theorem tile0284 : Checked
    (route [5, 7, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f170d0f0c0f0c]) (n := 45)
  decide +kernel

/-- 34 leaves below this path. -/
theorem tile0313 : Checked
    (route [5, 10, 11, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1708170f09170b091f0c0a0d1f1f0d27170e091f0b1f170d0c372f0c091f1f17090d17170d0c0a08,
    0x0127170917170c0a27170c0d1f17091f0e1f0b1f0c170f09170c0927]) (n := 45)
  decide +kernel

/-- 76 leaves below this path. -/
theorem tile0355 : Checked
    (route [2, 11, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f08081f0f0a0f0d0d0c170f0d170f0d090b090c0e0c0d170f0c17170f0e0f0f09080d0f0c0d0d,
    0x0f0c08170d170f0f170c0d081f0d17170c170d0b090b0f170d172f0c090f17081f0d1f170f0d0a0f,
    0x0d0f0a0d171717170f0f090f170d0a080c0d080f0f0917171f080c170a170d080f0a0f0d0d090f0f,
    0x011f0f17090f0f0f0f0d0908170d0d0f0f0f0f1709080d080f0f170f0d08080f]) (n := 45)
  decide +kernel

/-- 54 leaves below this path. -/
theorem tile0461 : Checked
    (route [1, 9, 7, 10, 1, 2, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0d0f0f0e1709270c270c0d0f1f0d17170d090f0f0d170d0c0a0f0f0a170f0d0f0f0c0c0e0c0e0b,
    0x0f0c0f0d0f0a0f0f090c0c0e0f0f0c170d0f0d1f0f090d17170d0a0f0c0f0f0c171f0c0d17170917,
    0x010f170d0f0d170d170c0f170d170f0c0d1f0f0c0d170f0d170c0a1f]) (n := 45)
  decide +kernel

/-- 41 leaves below this path. -/
theorem tile0692 : Checked
    (route [10, 11, 11, 6, 8, 7, 9, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0a09170f0b170a17090d0c0d170f0d171717170d0c0a171717080d0a0c1717170b17170d0a0c090e,
    0x1f0f170a090d171f0f090a0f170d170c1f170c090a0d0f170a0f09171f0a0f170c0f0f080a0e171f,
    0x010f]) (n := 45)
  decide +kernel

/-- 34 leaves below this path. -/
theorem tile0745 : Checked
    (route [6, 11, 9, 0, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170f0d0d17170a091717170f090d0a0b080c17170f0f080a1f090b1717170c0a27091f0e1f0b0b09,
    0x0127170f090d171f0f090a170b0b0f0f0f080d0f0f0d090f270d0b0f]) (n := 45)
  decide +kernel

/-- 60 leaves below this path. -/
theorem tile0812 : Checked
    (route [7, 2, 3, 11, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c0a0d091717091f090f0f0f090f170908170b0d170f0f0f080a0f0f08090f0f090e0d1f0b090c0e,
    0x170c0f0b270c0d1717170f0b0a27090c170b17170f090c0f0b0f0f0e1f0f0b090f0f0a1709170b08,
    0x01170f0c0f1709171f0a080f0b0f0f0f0c09170f170c090f0b080c170f0f0908171f080c0a0d0f17]) (n := 45)
  decide +kernel

/-- 37 leaves below this path. -/
theorem tile0839 : Checked
    (route [7, 1, 9, 8, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c0c0e0c0f0f080f0f0c0c0f1f0f0c0f0f0c0f0f0c0c0e0e0c08170f0f0f0f0f0c0c0e0c080a090e,
    0x011f0f0c0f0c0f0f0f0f0f0f0f0f08090f0b080f0a0809080f0a080f0a1f0f0f0f0f]) (n := 45)
  decide +kernel

/-- 51 leaves below this path. -/
theorem tile0892 : Checked
    (route [10, 0, 1, 2, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x17090d171f0d170e0e0a1f0f0d17170e1f080d17170d0f0f090f0d1f17090d0b090f1f0d0a0c0b0d,
    0x0c0b0d0c0f270c0f0f0a090f0f090f1f17090b17170d1f0e0c0b171717170d0c170d0b090f0f0d17,
    0x010f0f0f091717090c0d171f1f17090f170a0f170a09]) (n := 45)
  decide +kernel

/-- 67 leaves below this path. -/
theorem tile0924 : Checked
    (route [2, 1, 4, 0, 4, 8, 7, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x17170f0c170a0f0f0c0f0a090b17170c270f0f0c0a080f0f0d170d0a370e0f0f0d170d0b0b090e08,
    0x0f0d170d0d171f0d170c1f1f0c1717170d0c090d0f170f0f0c090d0a0d0f170d0f0f0f0c0d0d1f0e,
    0x0f170f0d0c0d0917170f0c090a0d170f170d170a0c0f0f0d1f0a0f0f0d0f0f0f080d0d0c090e1717,
    0x010f0f0f0d0d170f1f0c0d170f0c]) (n := 45)
  decide +kernel

/-- 62 leaves below this path. -/
theorem tile0951 : Checked
    (route [4, 10, 3, 1, 7, 8, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0f0b17090a0b1f0f0c170f0d170f0f090c0d0917170d0f0f0d0f0d170f0c0d0f0f0d0a09080f0a0a,
    0x27170f0c0a0d0a08170f0f0f090d17170c0d0f170f090a0d170f090f170a0d270d080a09171f2708,
    0x090a0f0b0f0f0a17170a0d0f0f09170f170a0e0c0d0a0f0f1f0a0f090f0b0a0f0f0f0a0d17170a0d,
    0x01172717]) (n := 45)
  decide +kernel

/-- 42 leaves below this path. -/
theorem tile1131 : Checked
    (route [7, 1, 10, 2, 1, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x1f0c1f0c0d170f0c0c0a0b1f170f0c0c0f0f0c0c171f0b0f0f0b170c170f0d0d0c170f0c0c0b090e,
    0x0f0f0d0c170c0f170a0f0f0c1f0d0c170f0c0c17170f0c0c171f0c0d0f0f0c0c1f171f0c170c0c17,
    0x011f1709]) (n := 45)
  decide +kernel

/-- 6 leaves below this path. -/
theorem tile1146 : Checked
    (route [5, 5, 13, 10, 3, 12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x011f170c2f091f1709170c0a]) (n := 45)
  decide +kernel

/-- 27 leaves below this path. -/
theorem tile1183 : Checked
    (route [13, 4, 12, 11, 2, 3, 8, 6, 9, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0d0e171f170c1f0b0e09170c171f1f0f0c170d0d1f1709170c0b0e3709170c08171f082709170c0b,
    0x01170f27081f170c1f0b170d0f0d]) (n := 45)
  decide +kernel

/-- 34 leaves below this path. -/
theorem tile1309 : Checked
    (route [2, 6, 8, 7, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0c0f170f0f0c0c0e0c170f0f0c0f0f08170c080d0f0f0c170f0c080c1717170c0f0f0c0c0e0c090e,
    0x010f170f0c090f0c170f171f080f0a170c0d09170c080f0c0f0f0c1f]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
