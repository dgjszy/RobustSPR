import SPR.N8.Atlas566.Route

/-!
# Kernel checks for 959 leaves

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

/-- 51 leaves below this path. -/
theorem tile0080 : Checked
    (route [3, 1, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0f0d0d270c170f0c09270b0c17170c0c0e0f0f0f0c0c0f0f0c0c0917170c0f0f0f0f0c0c0e0c0b,
    0x0a090f170a0f09170c0b0f0c1717170f0d170b0a1709170b0c0f090f0f0a0f0b0f090f170f0b0a0f,
    0x010f1f0c0f1f0f0d0a170d0d17170a0f0c0c171f0f0c]) (n := 45)
  decide +kernel

/-- 58 leaves below this path. -/
theorem tile0095 : Checked
    (route [11, 7, 8, 9, 11, 13, 8, 3, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0b0f0f080f0b1f0e0c170b1f0f0c170b170d0f0f090f0b081f0b17170c0f0b0e090c0c0f0d0f0d0d,
    0x0f0f091f170f0d090c0f0f0917170c0f0b0c170f0d1f170f0d0a0c0f0f090f0d0b090f0f080f0e1f,
    0x010f1f0c0f0f0c1f0f0b090f0f08170f0f080c0f0b0f0f0a0f080f0b0f0f0c0e090d0c0c]) (n := 45)
  decide +kernel

/-- 90 leaves below this path. -/
theorem tile0103 : Checked
    (route [12, 1, 7, 11, 13, 8, 10, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c090f0f0c0f0f0a0f0c0b170f0c090a0b090f0f0a170f0f0a170b0e170c0b170f0f0a0b090c0c,
    0x0a17170c170f0c0c0e1f0f0c17170a17170c170f0c0c0e0d0f0f080f0c0f0c080a0b0b17170f0c0f,
    0x0f0c1f0917170f0f0c0c0f170c090b0a090d0b0c0f170a170f0f0c0c1f170f0c0c170f0c090a1717,
    0x08171f0a090d0f170f0f0917080a0b0f0f0a0f0f0c17081f0f0f080a0f0f0c0f0f0c090e0a0b0c0f,
    0x010f0f090f170a0f170a090c0f0f090f0f0f0f0a]) (n := 45)
  decide +kernel

/-- 25 leaves below this path. -/
theorem tile0150 : Checked
    (route [12, 9, 7, 8, 11, 13, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x090c17170c1f1f0c1f1f0c090a1f1f270c0a090b170f0c0f0f090f0b0f0c0a170f0c1f0f0c0b090c,
    0x010f0f0917090f0f0a17]) (n := 45)
  decide +kernel

/-- 37 leaves below this path. -/
theorem tile0269 : Checked
    (route [11, 11, 6, 3, 4, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f090c0808171717090c0f0f0f080c0f0d0a1f170b0f0f08170b170e0c170f0f080c0f0d0a0b0d09,
    0x010f170d0f1717090c0f0f081f170b0c0b0f0f080f0f08170b0c0f0d0a0d0f0f0f0f]) (n := 45)
  decide +kernel

/-- 16 leaves below this path. -/
theorem tile0334 : Checked
    (route [5, 2, 11, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f171f0809170d1717170f09090f0a08170d0c170a170d170d1f17080f0c0d]) (n := 45)
  decide +kernel

/-- 3 leaves below this path. -/
theorem tile0368 : Checked
    (route [5, 4, 3, 8, 7, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f0f0d170d]) (n := 45)
  decide +kernel

/-- 4 leaves below this path. -/
theorem tile0417 : Checked
    (route [5, 1, 2, 7, 11, 13, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01170f17090f0c0d]) (n := 45)
  decide +kernel

/-- 63 leaves below this path. -/
theorem tile0446 : Checked
    (route [3, 11, 6, 8, 9, 3, 8, 10, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c270f170f0a0d1f0c0e0f1f0a092f0b17172f170c0a0e170c0f170a091f0b081f0c1f1f0d0d0a0c,
    0x0f0d0d0a0e1f0b0f170e0f0b090a08171f0a0d0f0f0f270f0d0d17090c170b0a1f0d2f090e0c272f,
    0x0e170b0f091f0d0a170f0f091f170a0d0a0f0f1f0a170b0a09171f0f0c170f17080f170a0f090f0d,
    0x01171717080f]) (n := 45)
  decide +kernel

/-- 21 leaves below this path. -/
theorem tile0470 : Checked
    (route [2, 11, 8, 11, 6, 0, 2, 3, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f171f0f0b090d0d080f0f0d170f0f0f0a0c091f0d1f0a08270d0d1f1f170e1f080d171f0d0c0d,
    0x010f]) (n := 45)
  decide +kernel

/-- 63 leaves below this path. -/
theorem tile0471 : Checked
    (route [9, 11, 8, 11, 6, 0, 2, 3, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d1f0f090b171717170d08170d0d1f0d0c170f0d0f09170f170f170d0c08170d0d170b1f0d0c090e,
    0x170f090f0b08170d08170d0d0f1f0a0f0b0b0c091f170c0f0b1f0f09170c1f170c080d0d171f0c1f,
    0x0d08170f0d1717170c170a0c1f0d081f0d0d171717170d08170b170d0d0f170f090f0b080f0f0d17,
    0x010f0f0f1708]) (n := 45)
  decide +kernel

/-- 63 leaves below this path. -/
theorem tile0493 : Checked
    (route [8, 12, 11, 2, 11, 6, 3, 0, 1, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170d0f170d0f0d0b170f17080c171708090f170f0b0f0d0a1f0f0d090b17170d0f0d0a0c0e0b0d0c,
    0x0f1709170f0d0f0a0d171f0c0f170f0d0a1f17090f170f0d0a170f0d090b0c0e270f0d0f0d0a081f,
    0x0f170f0d0a0c0f0f0d0f0d0a1f17170d0c0e0b0d0f170d0f170c170f0d0a171f0a2f1f0f0d0a0c0e,
    0x010f17270c17]) (n := 45)
  decide +kernel

/-- 42 leaves below this path. -/
theorem tile0641 : Checked
    (route [1, 10, 6, 7, 4, 6, 8, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170f0a170e0b0d0f1f0f0a0d0c1f0f0a1f0c081f0f0f0a0b1f0c170f0c0a091f170c170f0c090a0a,
    0x170c0d0a0f1f0a090f1f0a1f170a1f090d0c0f0f170c0a1709171f1f0c17080d0f170a090c0b1717,
    0x01171f0f]) (n := 45)
  decide +kernel

/-- 49 leaves below this path. -/
theorem tile0648 : Checked
    (route [1, 6, 11, 6, 8, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x1717091f0f1f0c170e1f0f0b090a0f0f171708090d0a0c17171f170b0a0c0f0f082f0c170a0a080b,
    0x0f0b0a090f170d17090f170b0d080a0c0f1f0c0f270c090f0f090a0f1f0d0f0f0d1f0d09170a080a,
    0x0117170817092f0f0b17170f170a0c0d1717]) (n := 45)
  decide +kernel

/-- 43 leaves below this path. -/
theorem tile0822 : Checked
    (route [4, 11, 2, 0, 6, 8, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170c0f0f0c0e0f0f0c0a080d0f0f0c170f0c1f0e0f0f0c0a170f0c0f0f0c0e0f0f0c0a080d0c0e09,
    0x0f0f0c0e080d0f17170e0e0c17170f0c0f0a0f0c0f170f0c0e0f0a0f0c080d171717170c090f0a17,
    0x010f0f0f080f]) (n := 45)
  decide +kernel

/-- 66 leaves below this path. -/
theorem tile0868 : Checked
    (route [1, 0, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0d0a0d170f17170d0a0f0b0c27090b1f17170d1f170d17090c0d0f170c0b080a172f0f0b0c090b0c,
    0x09170f17170d0a170b0c1709171f17090c170f0d27170d0c170f0b0927170f09170a0c1f0d0f0f0c,
    0x0b1f0f090f171f0b0a17090f1f0c0f0f0c170a0c0f170c0d0a0b1f0f0d0f0f0a0a0d0d1717270a0a,
    0x011f170b17090f090f17270c]) (n := 45)
  decide +kernel

/-- 11 leaves below this path. -/
theorem tile1019 : Checked
    (route [12, 4, 8, 11, 2, 6, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0117170c0f0f090f0a17170c370917170c1f090b0b0c]) (n := 45)
  decide +kernel

/-- 34 leaves below this path. -/
theorem tile1047 : Checked
    (route [1, 10, 6, 5, 0, 13, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x1f17090e170c170d0c171f0f0d0a0f0f0b0f0c0c0827170f0c0c170d17170f0c0f0d0a080b0d170c,
    0x011f1f0f0c0c170f0c0817170c1f0827170c0b0b270f0d170f0d090f]) (n := 45)
  decide +kernel

/-- 11 leaves below this path. -/
theorem tile1059 : Checked
    (route [4, 7, 9, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x011f1f37170e0d170c17170e170b170c090e1f0b170c]) (n := 45)
  decide +kernel

/-- 62 leaves below this path. -/
theorem tile1127 : Checked
    (route [10, 6, 4, 8, 11, 3, 2, 1, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0b0a17170d0c0d170f0b27270d0c091f0f090f0917171f0f0b17090a170b0c1f092f17090d0c0e08,
    0x090d0c0e27170b0f171f0f090a170b0a370d0c091f17170f1f0f090a170b0e1f0f0b080a0c171f17,
    0x0b0a0f17083f0d170f17081f0d0a090c0f0f170c170b0a271f090c0d2f1f171f0d1f0f0b090c1f17,
    0x010f1f0f]) (n := 45)
  decide +kernel

/-- 60 leaves below this path. -/
theorem tile1156 : Checked
    (route [7, 8, 10, 12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x17170f0f0f0f09080d0c080d0d17170c1f170d1f0c0b0f1708170c0f0a0a0f0d0d37170c0c0e0b0c,
    0x0d0d0c0b0f170c1f0f0c0c17170a0f0f170f0f0c080d0d170f0b170c1f0f0a0a0f0d0d0e170c0f0f,
    0x010f170c171717170d0b170d0d0f0f0f0f09080d17170f1708170d0e0b0f170f0d080f0a0f0d0a17]) (n := 45)
  decide +kernel

/-- 9 leaves below this path. -/
theorem tile1186 : Checked
    (route [4, 0, 10, 8, 6, 9, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x010f170f0c1f0b0e170c17170b170d0d0f0c]) (n := 45)
  decide +kernel

/-- 48 leaves below this path. -/
theorem tile1208 : Checked
    (route [1, 2, 0, 11, 8, 6, 9, 7, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0c0d171f0d171f270e27091f0c0d0d17170d1717170d0c0e17270c090b0f2f170c0d1f0d1f0d0c0b,
    0x0c0d1f170c170d0f0d0d0e0c1f170c0f0f0f080e2f17091717081f090e0b0f270b0c0d170f170b0d,
    0x010f1f1f0f0d0c0d17170b0f0c0f0f1f]) (n := 45)
  decide +kernel

/-- 30 leaves below this path. -/
theorem tile1270 : Checked
    (route [13, 0, 2, 8, 0, 1, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x080f0f0809170c0e0b0f1f17090e0f0c09271f0f090f0b170c170f0c090e0f170c0b0b0d0f0f0b0c,
    0x0117170c1f0b1f0c1f17091f0b170c0d0f171717]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
