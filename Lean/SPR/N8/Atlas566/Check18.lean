import SPR.N8.Atlas566.Check11

/-!
# Kernel checks for 974 leaves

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

/-- 47 leaves below this path. -/
theorem tile0023 : Checked
    (route [11, 7, 8, 11, 8, 10, 9, 6, 8, 0, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0f0a0a090c0d0f0d0f0f0c0f170c091f0f170c090f0a0f0d0f0d0d0f270f170c090d0f0d0a080c,
    0x0a0f0d0d0f170f0f0a0a0f0f0c170f0d0a091f0f1f0c0b170f0d0a1f0f0f090f0f0c0e0b0f0f080f,
    0x010f0f0f0f09090c0f270c0f0d0f]) (n := 45)
  decide +kernel

/-- 1 leaves below this path. -/
theorem tile0086 : Checked
    (route [4, 13, 8, 3, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f]) (n := 45)
  decide +kernel

/-- 8 leaves below this path. -/
theorem tile0180 : Checked
    (route [4, 3, 1, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011717170a0f0c170a1f0b0e0f0c0f0c]) (n := 45)
  decide +kernel

/-- 26 leaves below this path. -/
theorem tile0270 : Checked
    (route [2, 3, 5, 6, 13, 3, 4, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0b0f0f090f0f090c270c0e080f0f0f0f0d0d08170f0b0c1717170c0f0f0c0b0e170c0809170c0f0d,
    0x010f0f0f0c0f0d0d0f0f0a0f]) (n := 45)
  decide +kernel

/-- 25 leaves below this path. -/
theorem tile0349 : Checked
    (route [6, 5, 1, 11, 9, 12, 4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x17170c27090b170f090b1f170c270b1f170c1f170c0917170c0b170d0d0f0f0c170b0e17170e0b0c,
    0x01171717080c171f0c09]) (n := 45)
  decide +kernel

/-- 6 leaves below this path. -/
theorem tile0351 : Checked
    (route [12, 1, 11, 9, 12, 4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0f170f170c0c0d080d]) (n := 45)
  decide +kernel

/-- 85 leaves below this path. -/
theorem tile0468 : Checked
    (route [12, 11, 10, 1, 11, 6, 0, 2, 3, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170d0f090a0f0f0f090d170f170f0a080f0d0a0f0d0d17170c0f0b0e0c0e0f171f0a170b0a0b0c09,
    0x0f0f0a170d0f0d0d170b0a0f0f09170f0f0a0a170d0d170f0f170c0d27170a0f0d0f0d0d0a080f0f,
    0x0d0f0b1f0f0d0a080c0e0c0f1f0c170a0d0d0f171f0d0a170f1f0817170a170d0f0d0d0a0c0b1717,
    0x0c08170f170f0d0a0817170f0a0d0f17080f090f0b1f0f0d0f0a0f0d0a080f170f0d080f0f080f17,
    0x010f170f0f0f1709080d]) (n := 45)
  decide +kernel

/-- 64 leaves below this path. -/
theorem tile0664 : Checked
    (route [8, 10, 2, 3, 1, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170c170c0d171f0c0c0f0f0f170c0d090f170d0f0f090f170b0c09170a08170d170d170f0c0c0a0e,
    0x091f0f0e1f17170f0d0a0f0f0a090b0c170f0c170f0f0f0b0a170c0e0b170c171f0a0f0c090c080f,
    0x0f0f0a0d0f0c17170f0d0f0a0d0f1f091f0f0a0d170c0c1717170f0d0a0c170f0c0f170a0b170c0c,
    0x01170f0c1f0f0c0a]) (n := 45)
  decide +kernel

/-- 42 leaves below this path. -/
theorem tile0735 : Checked
    (route [2, 0, 10, 1, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170d170f170c0d1f0c0d0a0b0f170d1f170c0d17171f0d0d0f170c0f0f0c0d1f1709170a0c0d0b09,
    0x1f0f0c0d0f0f0d170f0c0d090f170d1f0f170c0d17170e0c0d0f170d170f170c0d0f170e0c0d080f,
    0x010f0f0d]) (n := 45)
  decide +kernel

/-- 36 leaves below this path. -/
theorem tile0776 : Checked
    (route [4, 11, 9, 1, 6, 7, 8, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170c0d0f0f0d170c0f0f08170c1f170e170f0e0c0e0f0f0f0c0e0a17170f0c170e1f0a0e0c0d0908,
    0x010f0f080f0c0f0f17081f170c0e170f0c0a0d0f0f0f0c170e0e0c090f1f170c]) (n := 45)
  decide +kernel

/-- 68 leaves below this path. -/
theorem tile0829 : Checked
    (route [4, 11, 11, 9, 0, 6, 8, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x1717170c0d0d170f0f090a2f091f0f0f081f090a1717170a0a09081f170f0917170c080a0b0d090e,
    0x090f170a0f0f0a0c17170c1f0b09080a090d0f170d1717091f0a2f1717090c0f17170c090a080d0f,
    0x0a0f0f0f080a17270a0f0b09171f0f0c090a08170f0927170908170b17170c0f0b1f0f0f0a0c170b,
    0x010f171717170c0d090d171f090f1708]) (n := 45)
  decide +kernel

/-- 72 leaves below this path. -/
theorem tile0836 : Checked
    (route [13, 8, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0d0f0f080c090e0d0c0f0f0c170f0c17171f0f0c0f170c170c080e0d091717080c0e0a0f17080c08,
    0x0f170f1f0e0d0a171717170f0a170f0c080a0e0d0c090e170f0f1708171f1f0f0f09080f0f080a0e,
    0x080e170c090d0c171f1f170c090e0f0f080c0a0e170c17170c170f0f080c171717170f0c0c0d0e08,
    0x010f0f0c171f0c0f0f0c1f170f1f080a0c0e090f1717171f]) (n := 45)
  decide +kernel

/-- 21 leaves below this path. -/
theorem tile0852 : Checked
    (route [0, 8, 9, 0, 0, 8, 2, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0f0c0f0f0c270c170f0c0f0d17091f1f0c1f0d0c090d2f171f0f0a0f0d0d0f2f0f0d0d270a0c090c,
    0x0117]) (n := 45)
  decide +kernel

/-- 45 leaves below this path. -/
theorem tile0880 : Checked
    (route [3, 11, 5, 9, 4, 7, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x080c170e37271f0a170b0c270e09080a170f1f0c0f170f0b0a0b17170b090a171f0f090a0b2f0909,
    0x3f0a170e080c271709270b091f170a27170d0c271f0b1f1f0d1f0b0c091f170c0f0e0e1f170a171f,
    0x013f1f1717080a170e1f]) (n := 45)
  decide +kernel

/-- 51 leaves below this path. -/
theorem tile0911 : Checked
    (route [11, 3, 10, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0a0c090b080d0f0f0c0f17170f0f17080c0a0c0b0f170f0f17080b0a0b090f0f0f170b0a0b090d09,
    0x0f1f0f171f17090c0b0a0b090c0f0f0a0f090f0f0a0f270b27170e0a0c1f1f0f170f0f0817090c0b,
    0x0117170c0f0f080f0f091f090b0f170f09170f0e0a0b]) (n := 45)
  decide +kernel

/-- 58 leaves below this path. -/
theorem tile0966 : Checked
    (route [0, 4, 2, 3, 8, 1, 7, 4, 11, 2]) := by
  apply checked (s := stream [
    0x170d0d0e0f0f170c0d170f0d170d171f0e0d090f1f090a170f170c0d170a0f0f0d170d1f0d090e0a,
    0x0b0f1f0a0d090f1f17090a0b0f17170a0d170f1f0a0c0d1f0b0f270f090a0f0b09171f170d0f090c,
    0x011f0f0a170f0c0d0f0f0f090f0d0c0d1f170a0f0f0a0d0f170a0d081717170d0a0f170c]) (n := 45)
  decide +kernel

/-- 19 leaves below this path. -/
theorem tile1026 : Checked
    (route [10, 8, 11, 8, 9, 6, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x010f170f0f0c17170c0f0f0f08081717170d0c1f1f0c080b0f0f0c0f0d0f0f0c080c0d0b0d0c]) (n := 45)
  decide +kernel

/-- 13 leaves below this path. -/
theorem tile1037 : Checked
    (route [4, 8, 8, 10, 3, 1, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0117171f170e0d170c1f0b0e170f1717080d170c170b0e08170c]) (n := 45)
  decide +kernel

/-- 37 leaves below this path. -/
theorem tile1138 : Checked
    (route [0, 8, 9, 1, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170f0d170c0f0c0f0f0c0f0c170f0c09170f0c1709170c0b0f0f081f091717090b0d170f0c0c0e0c,
    0x011f171f0c1f1717170c0f0d0d0c0b0e17270b0917172727080d170b170f0b090a0b]) (n := 45)
  decide +kernel

/-- 52 leaves below this path. -/
theorem tile1176 : Checked
    (route [8, 11, 13, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x1709170f0c0c0b370f17170c0d1f170c27090f0d0d0a170c0b17170f0f09170a0d0f0c0d0f0c0d08,
    0x0d27090f0f0f0c17170c090d1f0d0a170c0b171717170b1f09170f080a170c0e0d0f0c0d0f17170c,
    0x010f0f0c1f0f0d170f0d0c17170c09170f090f0c0c0b1f1f]) (n := 45)
  decide +kernel

/-- 73 leaves below this path. -/
theorem tile1203 : Checked
    (route [13, 2, 7, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x17090c0a0d0e170f0a0c0f1f0d1f0f0c1f0f090f0f0b1709170c0a0d0e0f0f090c080d090f0f0d0c,
    0x0c0a0b170f0c0c1717091f0c270a2f0d0d0f270d0f270d0f0c0f1f0b1f090f0f08170b170f09090f,
    0x090e170a09170c171f1f090f0f080a0e170c080d0e170c0d170f1708170f090c0d170f1717080d17,
    0x011f0f0f0c0d0f1717090f0f0c0a0d1f0c08270d172717171717]) (n := 45)
  decide +kernel

/-- 43 leaves below this path. -/
theorem tile1248 : Checked
    (route [13, 2, 8, 4, 7, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x172f0d171708170a17170f09170f0c0f1709080a0e091f27170a170f0f091f080a090e080d0c0e0d,
    0x080d171f0d0f0f0c170917170d0a080d1f1f0c1f17171f090a091f170a17171f1717090a0e0a0908,
    0x010f170f1709]) (n := 45)
  decide +kernel

/-- 68 leaves below this path. -/
theorem tile1264 : Checked
    (route [0, 10, 1, 0, 1, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0f0b170f0f0c0c1f0f0c0d0f17170b0a0f1f0a170f0c0d0c0b0a0f0f0a1f0f0c0f0f0c0c0e0c090e,
    0x0d081f0f170f0b0c17270c0d0a1f172f0a0e170c0f170e170c0d0c0b170f170d0f0f0c0c0e0c0a17,
    0x0c0e0b0d1f0c17171f0f0b0a0c171f0f0f0c0c0e0c17170f0c0c0f170a0d17170f0c0c0f0f0a0f0c,
    0x010f170c1f0c170f0a1f0f170b0f0917]) (n := 45)
  decide +kernel

/-- 14 leaves below this path. -/
theorem tile1302 : Checked
    (route [13, 8, 9, 0, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x01170f0d0f1f17090e0f0c0d1f0f0f080f0c0d1f2f170c0a09080f0c]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
