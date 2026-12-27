import SPR.N8.Atlas566.Check03

/-!
# Kernel checks for 956 leaves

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

/-- 79 leaves below this path. -/
theorem tile0021 : Checked
    (route [3, 4, 7, 8, 11, 8, 10, 9, 6, 8, 0, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f170f0c0f0b080f0f0f09080f0f0a0c0f0f080f0c0b090d1717090c0f0f090f0b0f0c080f0d0a,
    0x0b091f0f0f08091f0b0c0e170a0f0d0f0a0f0d0f0d0d170f090f0c0f0b0f0d0f0f090f0b0f0b080c,
    0x090d0f0f0b0f0f090f0b09080f0f0c0f0f0b09170f0c0b170d0f0a0f0f090f0b08170d0f0f080f0f,
    0x01171f0f170c0a0f170e0b1717170c0e170b0c170f170c0e0f0f0f0c170e0e0c0f170e170c0b]) (n := 45)
  decide +kernel

/-- 25 leaves below this path. -/
theorem tile0126 : Checked
    (route [11, 12, 7, 8, 9, 5, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0b1f1f091f0f0a0f0d0d1f170d0b0c0c171f0c1f0b17170d170f0d1f081f170d0b0c1f170d0b0c09,
    0x011f2f0c17170f0a0d27]) (n := 45)
  decide +kernel

/-- 18 leaves below this path. -/
theorem tile0155 : Checked
    (route [3, 11, 12, 10, 1, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f170f080c0f0b0f0917170f090f170f0c0f090a170b170d0d170f0c0f0b0817090a0c]) (n := 45)
  decide +kernel

/-- 45 leaves below this path. -/
theorem tile0317 : Checked
    (route [1, 7, 13, 5, 4, 12, 10, 11, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0a092717171f080d270b27170a170d0f0d0d0f170f080a0f170a170d0f0d0d0f1f0f0b0a0b090a0b,
    0x0f0f080b1f0f0a170f0f0a0a080c0f0d0d0a27170f0d1f0f0d0f170f0d0a0b0c1f1f170f0d0b0c08,
    0x012f171f172f0c080d1f]) (n := 45)
  decide +kernel

/-- 44 leaves below this path. -/
theorem tile0325 : Checked
    (route [8, 5, 6, 10, 13, 12, 2, 4, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0a0f080f0c0f170c170c0f170c170b170f08170b0c170f080f0c0c0d0e17170f0c0e0f0c0b08170c,
    0x08270c0d0f0f08170c170f08170c09170f081f0c170d0a171f170c0e0c0d17170e170c170c0b0f0f,
    0x010f0f080f0f0f0c]) (n := 45)
  decide +kernel

/-- 10 leaves below this path. -/
theorem tile0414 : Checked
    (route [4, 13, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01170f170a0f0f0a091f0b0e170c170d170b0f0c]) (n := 45)
  decide +kernel

/-- 75 leaves below this path. -/
theorem tile0542 : Checked
    (route [3, 9, 11, 13, 7, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170c080a0e0f170f0a17080d0c0f0f0b1f0a1f17091f0b0f0f0b0f0f0b0d1f0c0a0e170f0a0c090d,
    0x0f170c0b1f1f0b091f0f090f170c0b08170f0f0f0c0a0b0f0f170a0b09170f090c1f170f0f090c0d,
    0x170a17090c1f1f090a17170a0f0f0a09170c0d1717090f0c0f0a0f0d0c0d171f0a0f1f0d0c170f08,
    0x01171717091f171709080c0d0f0f0f080f091f17090b0d170c0c1f0f090f]) (n := 45)
  decide +kernel

/-- 71 leaves below this path. -/
theorem tile0554 : Checked
    (route [6, 9, 3, 12, 4, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1708170d0a1709170b0b091f0d0d0f0f17271f0e0d081f0c0d2f270e2f270e09270c1f0d0d1f0b0c,
    0x171708170b0b0c1f170d0f0f0d170f0c170d080f1708170d0b0c1f0f1f08170d0f1f0a0b0c09170f,
    0x0f0d080f1708170d090f0f0f0d08170d0b1f0f090b0f1717170c170b0808270d0f0f08170d1f0b0e,
    0x010f170f0f17080d0f170f171709080c0d09080d1717]) (n := 45)
  decide +kernel

/-- 55 leaves below this path. -/
theorem tile0564 : Checked
    (route [0, 2, 3, 11, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0d170d081f0e1f170d1f0b1f170d0909170f170d1f17170f0a0d0c09170d0d171717090d0d0c0e,
    0x0d090c171709170c0f0b0d0d1717090f0c1f1708170c17170917170c0a090f0f090c0d0d17170d17,
    0x010f0f17090d1f171f08091f170f0d0d0f1f0f0b0817170f0d170b08170a]) (n := 45)
  decide +kernel

/-- 37 leaves below this path. -/
theorem tile0565 : Checked
    (route [7, 2, 3, 11, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f09170c0a091727090c0d0d1f0f0f0d170d0c1f0f0f0d170d0c0917170f0d0d0f171f090d0d0c0e,
    0x010f17091f170d170f0c0d0d170f09170c0f0c1f0f0c1f0f0c080f0f0c0f0b170917]) (n := 45)
  decide +kernel

/-- 48 leaves below this path. -/
theorem tile0606 : Checked
    (route [7, 5, 1, 11, 9, 13, 7, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c17170c0f0c0f1f0d0f0f0d0f0f080c1f171f0c0d080e0f0f080c090a0e0f0f0f0f080b090f0a0c,
    0x0f1709080d0c0e170f0917170f0f0f090a0e0d170b0c09271717080f0c0f0f090f170a0f0b0b090d,
    0x0117170c170c271717090f0b0f0f1709]) (n := 45)
  decide +kernel

/-- 24 leaves below this path. -/
theorem tile0635 : Checked
    (route [9, 6, 10, 1, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f270a0f170c0f0f090a17170f0c0a17080b0d171f0f170b0a0d091f0f170a1f0b0c17170b090e0c,
    0x010f270f0b0a0f09]) (n := 45)
  decide +kernel

/-- 33 leaves below this path. -/
theorem tile0725 : Checked
    (route [7, 10, 1, 9, 4, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x1709270a0f0f090f0a0c080d0f1f170d0d0f0f0a170c0d170f0f0e0b170f090a0f1f0f0a0e0c0d09,
    0x010f170d0f170d170c0d0f0f0a1709170f090a0f1f17090e0c1f]) (n := 45)
  decide +kernel

/-- 8 leaves below this path. -/
theorem tile0859 : Checked
    (route [2, 8, 7, 0, 8, 2, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x010f170c0f0f0c1f170f0c0d0809170a]) (n := 45)
  decide +kernel

/-- 20 leaves below this path. -/
theorem tile0944 : Checked
    (route [11, 10, 1, 0, 8, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x010f170f0f0f0d0a170d17090a0d0f0f0d170f0f0d0a170f090d0c0f170d0a17170f0d0a170d090a]) (n := 45)
  decide +kernel

/-- 44 leaves below this path. -/
theorem tile0970 : Checked
    (route [1, 4, 2, 3, 10, 8, 1, 7, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0f090f0d0a1717170f0a0d0a0f0f0a170f0e0a0d0b1f170d0f0a0f0f0e0d0a0f170f0e0c0f0d0d08,
    0x0f0f0a0f0f0f0a0a0917170a171f0a0e0d0b0f17090f0f0f0e0c0d0a1f0f0f0a1f0e0c1f0d0d1f0f,
    0x010f17090f0f090d]) (n := 45)
  decide +kernel

/-- 71 leaves below this path. -/
theorem tile1000 : Checked
    (route [8, 10, 7, 2, 1, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0c0c170f170b0c1f0d171f0c170d1717170c0f0d0c1f0d0b0a0d170f0f0d170c0e0f0c0f0c0c0b09,
    0x0b0c1f0d0d0c170f0c0f0f0a0f0c170d0f0d0d170c0f0c0c0e0b1f0f0f0c170c170f0c0c0e171717,
    0x0c170c1f171717080a171f170d0c0b0d1f17170c0c1f0f170c170d0b0f0f0c1f1f0c0f0d1f0f0d08,
    0x011f0f1f0c17170c0c170f0c0f0c0c0e1f170f0a0d1f]) (n := 45)
  decide +kernel

/-- 1 leaves below this path. -/
theorem tile1007 : Checked
    (route [4, 3, 12, 5, 13, 4, 2, 6, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x010f]) (n := 45)
  decide +kernel

/-- 51 leaves below this path. -/
theorem tile1025 : Checked
    (route [3, 8, 11, 8, 9, 6, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x17170817170c090b1f17170d0c090b171f0d170c170b2717170d170b2f0817170d0c0d0e080d0c0a,
    0x080d0d0c2f0f170c1f17170c0c1f1f170b170c0d1f170b170c081f0c0d17170c171717080a170c0d,
    0x011f171f1f0c17170c1709170c17170c17090b372708]) (n := 45)
  decide +kernel

/-- 24 leaves below this path. -/
theorem tile1117 : Checked
    (route [1, 2, 7, 8, 9, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0c0e171f170c0b0f0c0c170f0c371f0f0c0f0c0c0a0b17171f0b0f0f0c0f0c0c0e1f170f0c0c0b09,
    0x011f171717170c0b]) (n := 45)
  decide +kernel

/-- 54 leaves below this path. -/
theorem tile1123 : Checked
    (route [8, 6, 4, 3, 2, 1, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f0c0c5727170c1f170b170c08170b1f0c2f0f0b170c170b090e17170d0f0b0d1f0c0f0f0c0c0a08,
    0x09170b09270c0e271f091f09170b0d171f0f090d0c0f170f0f0c0c0e0c0a270f09270d170b170c0f,
    0x01371709170b2f0d270c0f170f0f0c0c0e0c370f1f082f0d170b2717]) (n := 45)
  decide +kernel

/-- 51 leaves below this path. -/
theorem tile1265 : Checked
    (route [7, 10, 1, 0, 1, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0f0c0a0f0c27170f0f0a0c0f0f0c170d090f2f0a17170f0c0d0c0b0a1f0f170d0f0f0c0c0e0c0e09,
    0x170c0a09171f0b17170a0f0f0c0d0c270f170a1f0d0c09080a0f0f0a27170c0f0f0c0c0e0c0e1717,
    0x010f1f0e0f0f0d0c0f0c17270c1f170f0f0a0c0a1f17]) (n := 45)
  decide +kernel

/-- 56 leaves below this path. -/
theorem tile1267 : Checked
    (route [1, 11, 6, 0, 2, 8, 0, 1, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0c0c170f170b0a0f170b0c0d0809270f0f170c0a0d0f270c0e170b2717170f170c0e0a0d1f0b0c0b,
    0x0d1717170c0a0f170b0c0d080f0f0f0c0c17170c0d0f0f0f0b0a170f0c0c0d172f0d0f17170d0e17,
    0x011f0f0f0d0f1f0b0d0a0f0f0c170d170f0c0d0c1717170c0c0f1f0a17170b0c]) (n := 45)
  decide +kernel

/-- 12 leaves below this path. -/
theorem tile1297 : Checked
    (route [13, 1, 9, 0, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x01172717090a270c170f090f0f0b17091f1709080a0d1f0c]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
