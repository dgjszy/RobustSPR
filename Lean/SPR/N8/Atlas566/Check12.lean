import SPR.N8.Atlas566.Check05

/-!
# Kernel checks for 943 leaves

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

/-- 3 leaves below this path. -/
theorem tile0115 : Checked
    (route [5, 2, 5, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f17090f0c]) (n := 45)
  decide +kernel

/-- 75 leaves below this path. -/
theorem tile0125 : Checked
    (route [10, 4, 12, 7, 8, 9, 5, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0917170a0f0d0f0d0f0a0d0f0f0c170d170f0d0b0b0c17170d170c170f0808170f080b170c0c090e,
    0x0d0d0c17170817081f0b171708170a0f0d0f0d0f0a0d170c0c1f270d170f0d0b1717170c0a17170c,
    0x0f0d0b170c09271f0f0d0d1f170d0b170f0f080c1f17170c0a0917170c0b171708170a0f0d0f0a0f,
    0x011f0f1717090e170c17080a170f0a0f0d0f0a0d170c170f0c170d1f081f]) (n := 45)
  decide +kernel

/-- 11 leaves below this path. -/
theorem tile0162 : Checked
    (route [5, 10, 11, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0117170c170b17170c0d17170c170d081f170f090d0a]) (n := 45)
  decide +kernel

/-- 65 leaves below this path. -/
theorem tile0200 : Checked
    (route [6, 5, 3, 9, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0d0f0b17170c0f0b170d080b270a1f1f0c0f170c17090f0b0b1f0a091f0d170a170d0f0f0b0d0c,
    0x1f0b0c170d170f0c0d17270f0d0c091f170c170d1f0f0c0d0a0817170c0f0d170f0f0c080c0f170a,
    0x0c0d1f27170d0c0b0f0f0b170c0f0f0b0f0c0d0a1f270f0d170d0c17170c170f0c0d0a09170f0f0a,
    0x01170f170c0c170d1f0f]) (n := 45)
  decide +kernel

/-- 17 leaves below this path. -/
theorem tile0307 : Checked
    (route [12, 10, 13, 7, 2, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0c0f170c0f0f090f0f170c0d170f0b0f0f09170c170f0c0b0e090d081f0c0d]) (n := 45)
  decide +kernel

/-- 2 leaves below this path. -/
theorem tile0465 : Checked
    (route [3, 1, 11, 6, 0, 2, 3, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x013f270c]) (n := 45)
  decide +kernel

/-- 47 leaves below this path. -/
theorem tile0523 : Checked
    (route [7, 13, 8, 12, 4, 3, 9, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f0c080d170f0c170b17170d0f1f0f0d0a090f1f0f090a0b0e170f0c170d0f0d0a170d0d1f0c0b,
    0x170d0f0f0c090b0c0f0d0d170f0c1f0b170c0c0e0f17270c0d0f0f1709080f0c0f0a0f0d0d0a0f0f,
    0x01170f0f080c170c170f1f08170f]) (n := 45)
  decide +kernel

/-- 33 leaves below this path. -/
theorem tile0530 : Checked
    (route [5, 9, 11, 13, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0f170a0f0c0f170c170d1f0c0d0917170a0f0f0a0f0f090a170c0d17170a170c09080f1f0d0c0b,
    0x011f1709170f170a170c0d0f0c17170a0f170c0b171f0c0f0c0a]) (n := 45)
  decide +kernel

/-- 47 leaves below this path. -/
theorem tile0567 : Checked
    (route [7, 9, 3, 11, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0e171717170d0c1f0d0d0f1f0a0f0b1f0c1f170c090f170c0b0d1f0f1f0d1f0d1f170d090c0e09,
    0x0c0f0f0c080a0f17170c0f0b0a09171f17080d0c0d17170c0b0d1f17090f0b0f270d1717170c0d0d,
    0x0117171f0c1f0d0d27170c1f1717]) (n := 45)
  decide +kernel

/-- 53 leaves below this path. -/
theorem tile0601 : Checked
    (route [8, 7, 10, 11, 1, 11, 9, 6, 7, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0a0d0c170f0f170c1f0d170a0d0c0f0f0c170f0c0f0f080f0c0f0f09170c080b170f0c0a0d0c0e0d,
    0x0f0f0a09080f1f09170f0f0b09080e0f17080a0d0c1f170f170b09170c170f0f0b09170c080f0f08,
    0x010f0f0f0c170c0d170f170f0d0c0d171717090d0e2f0f1f0917]) (n := 45)
  decide +kernel

/-- 39 leaves below this path. -/
theorem tile0605 : Checked
    (route [0, 5, 1, 11, 9, 13, 7, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1709090d0c1f170c0f0c170f0b0f0f0d170c17170f090a0f0b0b0e1f0c090a0e0f0f0f09090f0a0c,
    0x010f1f090f0f0d0c1f1f09170b0f170f17090f0f09080e0d0c0f0f0817091f0b09171717081f]) (n := 45)
  decide +kernel

/-- 58 leaves below this path. -/
theorem tile0651 : Checked
    (route [10, 0, 13, 11, 6, 8, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0d0f170f0c0d170a09170f0d170f090d170a081f17170a0f0a0d1f0d170f0c170a0d091f1f090a0a,
    0x080a1727271f0c0d0a1f0f270a0c0f1f0a090e0b17171f0a170f170a0c0d0a090f0f0f09170c170a,
    0x010f0f270c0a0f0f0d0f170a1f0c0d17170d17170c0d090f17090f0f0a0d0f170a170c0d]) (n := 45)
  decide +kernel

/-- 93 leaves below this path. -/
theorem tile0701 : Checked
    (route [9, 7, 8, 10, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c0f0f09170f0c0c0f170a0d0f0f0c0c0e170f0c0f0d0f0c0f170d0f0f0a0d0f0f0c0c0e0a080e09,
    0x0f09170f0f0a0f0f0c0c0e081f170f0c0f0f0c0c0e090f0f090f0f09170c0f0f0c0c0e0a17170c0f,
    0x0f0c1f0f0f090c0f0f0c0c0e0809170f0d0f0c0f0f0d170f0d0c0f0f0f0c0c0c0e0a0e08170f0c0f,
    0x0c1f170f0c0f0f0c0c0e0f0f0a0f0d1f0f0f0a0c0f0f0c0c0e080f0f0a170f0c0f0f0c0c0e170f0c,
    0x010f0f090f0f0f0f0f0f0909090f1f0f0f0c0c0e0a080e09170f]) (n := 45)
  decide +kernel

/-- 61 leaves below this path. -/
theorem tile0719 : Checked
    (route [7, 3, 1, 2, 4, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x17170f0b0b09171f090c17170c170e0f0f0c270b091f17081f0e0f0f0c0f0f0c170b0b090c0e0d0a,
    0x170b1f170e0f0f0b08270b0c1f17170c0c0f170c0b090e0d0f170d171717092f0c0e0d171f17080e,
    0x170d170b170c1f17170c0d271f0c090e170f0917081f0b17170b0c0f0f0b0f0c270b090f170c170e,
    0x0117]) (n := 45)
  decide +kernel

/-- 64 leaves below this path. -/
theorem tile0759 : Checked
    (route [10, 1, 7, 13, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c170d1f1f170f170a0b170c1f170a090d0e0d0f1709170f0f0a0f090b0d0a0c17170f0a0d0f0c0c,
    0x0a090e1f170a17171f0a0d0f0f170c0a0b0f0f0f0b0a09170f09170a170f0a090a0e0c0d0f0f090f,
    0x090d170f0f0d090a0f0f0917170f0c0a0b1717090f0c0a0d1f170a1f0f0b1f1f0c170d0a171f0f0d,
    0x01170f0f0a0f0f0b]) (n := 45)
  decide +kernel

/-- 29 leaves below this path. -/
theorem tile0866 : Checked
    (route [11, 7, 8, 2, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0f0f0d0f0f0f0c17170f0d0c080d170f090d0f1f0d0a080f0f0d0f0f0d1f170a0f0a0d08170d0909,
    0x010f0f0f170d0c0f1717170d08090c170a08]) (n := 45)
  decide +kernel

/-- 43 leaves below this path. -/
theorem tile0873 : Checked
    (route [11, 0, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x270a0f0f090f0f090f0f1708080c0d0e0b0a170f170c0f1f0a0f091717090c0b270f0a0d0a090c0d,
    0x090c0f171f090b2f090f0f270a17090b0f0f0f090f0f090f0f081f090a0b0b170f090f1717080d0c,
    0x010f0f090f0f]) (n := 45)
  decide +kernel

/-- 54 leaves below this path. -/
theorem tile0907 : Checked
    (route [8, 1, 5, 4, 3, 10, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x1f170e0b17170f0d0d171f0d170e0e0c0b0f1f0c0f0f0c170d0f0f0d170c17170c170e0e0d0b0a08,
    0x17170d170e0e0c17170d0f0f0917170c0e0f0f090f0c080d170f1f0c0d170e0e0a0b0f171f0e0c1f,
    0x010f0f080f0f080f0f080f0917170e0a0b0c1f0f0d1f0e1f1f0f090d]) (n := 45)
  decide +kernel

/-- 16 leaves below this path. -/
theorem tile1093 : Checked
    (route [12, 2, 3, 0, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0117271f17090c0d0f17270c0d2f17271f17090b0e1f17090b0c1f470c090d0c]) (n := 45)
  decide +kernel

/-- 20 leaves below this path. -/
theorem tile1104 : Checked
    (route [9, 3, 11, 7, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x01171f270c0d271709270b2f270d272f081f0e0e1f170917090b0c27371f170e17090e1f0b0c090d]) (n := 45)
  decide +kernel

/-- 17 leaves below this path. -/
theorem tile1177 : Checked
    (route [4, 1, 6, 9, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x010f27170c0e0f0c0f17080f0c091f0b170c0f0f090f0c170f091f0b1f0f0c0c0e0d]) (n := 45)
  decide +kernel

/-- 38 leaves below this path. -/
theorem tile1178 : Checked
    (route [1, 11, 1, 6, 9, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0c0d0d081717171f0d0a170b0c171f17170d0c0d2f0b1f271f0f0c0c0e1f0b17170d0f0b0d0c0a0b,
    0x0117171f0c0c17171f0d0a1f0f0d0c0d170f170c0c17170c170f0f0c0c0f0d0c0f170b0f]) (n := 45)
  decide +kernel

/-- 51 leaves below this path. -/
theorem tile1322 : Checked
    (route [1, 11, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0a2709271f17270827090b272f0827091f0b0b0a17271f0b0a09080e0c0f170e17093f0b090a080a,
    0x0a0f1f1709170b0a093f47272f0f0b27090a170f1f0f090a0d370b08171f172717090a2717090e0c,
    0x0117172f170f091717090f0b08171f37080a27090e0c]) (n := 45)
  decide +kernel

/-- 7 leaves below this path. -/
theorem tile1325 : Checked
    (route [9, 6, 4, 1, 0, 2, 4, 0, 8, 11, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0117172f0c171f17090c0e0a1f09]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
