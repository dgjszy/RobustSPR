import SPR.N8.Atlas566.Check23

/-!
# Kernel checks for 965 leaves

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

/-- 78 leaves below this path. -/
theorem tile0019 : Checked
    (route [7, 11, 1, 11, 8, 10, 9, 6, 8, 0, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c0e0f0f08091f0f0f0f090e0f0d0d0b0a0c090b0c171f0c0f0d0f0a0f0d0f0a0f0d0f0a0f0d0d,
    0x0a0c1f1717090a170f170a0f0f0c0e0d171717080f0d0d0a0b170f090f0f0f08170b0d17080b0f0f,
    0x0b270f0d0a0d0f0f08170b0f080f0f0b0f0f0c0b0e0f170f0b0f0a0d0f0f09081f1f0f0b0f0d0d0e,
    0x010f0f170a091f0f17090a1f27170f0f080c0a0b090c1f0f270a0f0f09090b1717171f0c]) (n := 45)
  decide +kernel

/-- 38 leaves below this path. -/
theorem tile0169 : Checked
    (route [1, 5, 11, 12, 10, 11, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x090f0f0f0b170d0a0e0c170f0d0f0b170f17080f0d0a0f1f0f0d0a090f1f0f0d0a0b0c170f0d0e0b,
    0x010f0f1f081f0d0a271f170d0a17170d0f170f0d0a080b0f170f0d0a1f0817270f0d0a0b]) (n := 45)
  decide +kernel

/-- 41 leaves below this path. -/
theorem tile0183 : Checked
    (route [11, 12, 2, 11, 3, 1, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0d1f090b270f0f0c170f0d0a17170a090b0c0d27170f0d0c080a0e0f0f0b2f1f17090c0a090b0c,
    0x170c170f0f0c0a1f17270a0c0e0f270a090b17170c17091f17170c0a27170f0f0c0f090b0c17170f,
    0x0117]) (n := 45)
  decide +kernel

/-- 2 leaves below this path. -/
theorem tile0254 : Checked
    (route [5, 4, 7, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0d]) (n := 45)
  decide +kernel

/-- 68 leaves below this path. -/
theorem tile0287 : Checked
    (route [11, 3, 4, 12, 7, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d080f170f0d0d0f0f0f0f080f0a0d17170c17170c090b08171f170c170e080b090c0e0f0d0f0a0d,
    0x0c0e0c0b090e0f0f17090f0a0d170c0f170f0c0d0f170f0d0d1f170b0c090e0b080f0f0f0f090f0d,
    0x0c0d0f0f080f0c090f0f0f0d0f0d0d0f0f090f0f0f0f080f0a0d0e0c0f0f0f0f0d0d08170f170817,
    0x010f0f0f0f1f0d08090d0f170d0f0f0f]) (n := 45)
  decide +kernel

/-- 12 leaves below this path. -/
theorem tile0327 : Checked
    (route [13, 10, 13, 12, 2, 4, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f080f0f0a0f0b0f08170c170f0b0f080f0c090d0f0c]) (n := 45)
  decide +kernel

/-- 60 leaves below this path. -/
theorem tile0395 : Checked
    (route [10, 13, 5, 6, 4, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x171f0c090b0f0f081f0c1f170e170c0b0c0f170c17170c0f0f0c090b17170c17170c0b0c0f0d0a09,
    0x0b0c0f170c0f0f0c091f170c17170c090b171709170c17170c0b0c0f0d0a170f090f0f080f17080c,
    0x010f1f0c0f170c091717081717080f0e0c0f17081717080c090b0f0f08170c1f170c0927170e170c]) (n := 45)
  decide +kernel

/-- 49 leaves below this path. -/
theorem tile0517 : Checked
    (route [13, 3, 1, 12, 4, 3, 9, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0b0f0c0f17170c0f0d0a17170c0c0f1f0f0d0a1f0c090f170f090f0d0a170c0b0e1f0d0d08270c,
    0x270c0f170a1f0c090f170a170c0b0e170d0d0f0f0f0c1717170c170f0c090d17170c170c0b0e0d17,
    0x010f0f17170c0d0d1f0f09170b170c0f0f0d]) (n := 45)
  decide +kernel

/-- 60 leaves below this path. -/
theorem tile0598 : Checked
    (route [1, 0, 10, 11, 1, 11, 9, 6, 7, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0d1f0f0c170f0f0b0c0f0f0c0a0d0f0f0c170b170f0c0a0e0f0f0a1717170e0b1f0a0d0c0d090b,
    0x170c0d0a170f0f0f0b0c0d17170c0a0e170f0f0a1708170f0c0e0d17170e0a0c0d0f0f170c170f0c,
    0x010f1f170f0a0e0b1f1f0f0a0d0c0f0f0f0c170f0c0d0d170f0b17170c1717170c0a0b0d0f17170d]) (n := 45)
  decide +kernel

/-- 26 leaves below this path. -/
theorem tile0603 : Checked
    (route [2, 13, 7, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f080f0c090f0a0f0c0d0f0f0d0c0f0f0c0f0d0f0d0f1f1708090f0a0f0c0f0c0d080f0f0a0c09,
    0x01171f0d0f0c0f0c0f0f0d0f]) (n := 45)
  decide +kernel

/-- 65 leaves below this path. -/
theorem tile0621 : Checked
    (route [9, 6, 8, 2, 7, 8, 6, 4, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170f0c17170b090b1f27090a171f091f0a0c0d08170f0c17080f0c0f27170c1f080d17170c0c0e0c,
    0x091f170c1f17170c0b090c27170c1f0f0c0f1709170c0b09171f090c0a0d1717090f0c1f170c1709,
    0x0d091f0c0f17090f17090e171f090c170f0f090e270c080f1f170c0b27170c271f0c0b0f170c0b0b,
    0x010f170e170c172f170c]) (n := 45)
  decide +kernel

/-- 63 leaves below this path. -/
theorem tile0649 : Checked
    (route [8, 6, 11, 6, 8, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0d170d0a09171f1f080a0f1f0a090b0c170f270a0c0b0f170f1f090c0d1f171f0c0d081f0a0a08,
    0x0f0f0f17080c090f0f0f0f0f08090c0d08170a0a17171f0d0a2f090f1f0a0f17090f0f0d080a170f,
    0x1717171709170e0c0d0f170f0a0d171f0c0b081f17172f170e0c0d0a090c17170f0f0817090a0c0b,
    0x0117170d1709]) (n := 45)
  decide +kernel

/-- 41 leaves below this path. -/
theorem tile0764 : Checked
    (route [2, 1, 6, 0, 8, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x090c080d0f0f170809170c0f0f0c170f0c170c0d080c0f17170f0c0d0f0c171f0c0f0f0c0c0e0e0c,
    0x170f0c0d170f0f0f0f0c090d0f0a090f171f0e090c0f0f0c1f170c0f170c0e1f0a0917171f0e0f0a,
    0x010f]) (n := 45)
  decide +kernel

/-- 12 leaves below this path. -/
theorem tile0806 : Checked
    (route [3, 3, 9, 4, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0127171f0c17170c0817270c090d17171f0c0f0b17090c0e]) (n := 45)
  decide +kernel

/-- 8 leaves below this path. -/
theorem tile0867 : Checked
    (route [1, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x010f172717081f0f0b0b0a0c0f090f09]) (n := 45)
  decide +kernel

/-- 10 leaves below this path. -/
theorem tile0945 : Checked
    (route [2, 4, 8, 0, 8, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x011f0f0f0d1f0d170a0917170f0d0d1f0d08170a]) (n := 45)
  decide +kernel

/-- 32 leaves below this path. -/
theorem tile0952 : Checked
    (route [11, 10, 3, 1, 7, 8, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x080a170f0f090f0c08170d0f0a0a170f1f0a0f0a0d1f0d0f0f170d080f1f0a0f0b0f0a0d170d0809,
    0x011f0f090f17170c0d0f170a0d0f171f0c170b0d0f170a0d]) (n := 45)
  decide +kernel

/-- 50 leaves below this path. -/
theorem tile0979 : Checked
    (route [0, 13, 9, 4, 1, 0, 8, 7, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0c0a171f0f1f0a0d0a17170d1717170a0d0f170a1709170d0d0a0c1717370a0f1f0a09170b0a0b09,
    0x1f09170b0d0c1f0f0f0a170d0917170f0c0d170f0f09090d080f0f0d1f0d1f1f17170c0f0d090e0d,
    0x0117170f0b1f090a171f170f090d0a0f170f0b0a]) (n := 45)
  decide +kernel

/-- 21 leaves below this path. -/
theorem tile1008 : Checked
    (route [1, 11, 3, 12, 5, 13, 4, 2, 6, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f0d170b170f0c0c1f1f0c1f170c0b170c0f0d0a0f0f0c0f0d170c170f0c08091f0f09170d170c0b,
    0x0117]) (n := 45)
  decide +kernel

/-- 65 leaves below this path. -/
theorem tile1089 : Checked
    (route [4, 7, 1, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0d370b1f17170b170c0d0a2f1f090b0b170f0f0b1f0d0f0f0d0a0b17170c171f0d0a270b0b090e0d,
    0x1f0f0b0a17170d0a270b0b1f171f0d1f0b0b090f0f0c1f0f0d171f0b0f0c0d171f0d0a0b1f17170c,
    0x170817090d17171f0c1f090a1f1f17170c1f17090b0c0a17270c090e0d3f17090b0b0f1f170a0b17,
    0x0117170c0f170c090f0f]) (n := 45)
  decide +kernel

/-- 30 leaves below this path. -/
theorem tile1106 : Checked
    (route [1, 9, 4, 11, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f0f0f08171f0d0c0b0d0c171717170c2f1f080d0c0d1717170817090c0b0b0f1f0b2f170b0b090e,
    0x0127172f0e17170f090a0f170b1f090d0c0d0f0f]) (n := 45)
  decide +kernel

/-- 43 leaves below this path. -/
theorem tile1277 : Checked
    (route [3, 1, 7, 1, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0f0f0c080d17170c0927170f0917170c0c0e0c0e0c0e1f1f0f170c17170f17170c0e0c0e0c0e0c0b,
    0x0f0f0f0c17090a0c0d0e0f0f080c17170f170c17081f090d171f17090c0e0c1f0f090f0c1f1f1f0c,
    0x010f170c1f17]) (n := 45)
  decide +kernel

/-- 64 leaves below this path. -/
theorem tile1286 : Checked
    (route [13, 0, 11, 1, 6, 2, 0, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x1f090a0d0f171f0b0d0c170f0c2f1709270c0d17170c0b0b090f1709170f0b0f0c0f1f0b090d0c0d,
    0x1f1709170b0c0f0f081f0f0b090f0f080c170f0c17170b09170f0c0c080a0d1f0f0c1f1f0b170f08,
    0x0f090f0a0c0d1f17090f17090c1f0c0d17171717090e1f0c0d170c1f1f080f170a09171f0a1f090b,
    0x010f0f0c0f17090f]) (n := 45)
  decide +kernel

/-- 27 leaves below this path. -/
theorem tile1294 : Checked
    (route [4, 6, 1, 9, 0, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0c170f0f0c0c17170f0f0c0c0e08090f0f09170c17170c17091f1709080d17270f0f0c0c0e0c0a0e,
    0x0117170f17080d0d0f0c3717170c]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
