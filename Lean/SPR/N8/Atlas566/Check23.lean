import SPR.N8.Atlas566.Check16

/-!
# Kernel checks for 964 leaves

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

/-- 95 leaves below this path. -/
theorem tile0003 : Checked
    (route [1, 11, 2, 6, 8, 0, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0b09170f0a0f0b0f080c1f0f0c170b0f0f0a0f0b090f0f0d0a170b170f0a0c090f0b0f0c0b0f0d,
    0x0f0a0d1f0f0c09170f0d0f0a0a0b0f0f0a0f0b0f0c0c090b0f17170e0f0c080f0f0f0f0a080f0a0d,
    0x09080a0b0c0f0f0a0f0a0f0f0a090f0f0a0b170c0f0f090f0c0f0b080c17170a0f0f0a090f170f0c,
    0x0d080f0a0d0f0f0f170f0c0b080f0a0d090f0f0f0d0f0a0d17170a0917170f08170c170a0d0f0f0f,
    0x0117170f0f0a0c1f090b170f0f0a0f0c0b0f0f0a090c17170c090f0f0f17]) (n := 45)
  decide +kernel

/-- 8 leaves below this path. -/
theorem tile0016 : Checked
    (route [4, 8, 10, 9, 6, 8, 0, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0a17090f0b0f0c0f0d17080f0c]) (n := 45)
  decide +kernel

/-- 72 leaves below this path. -/
theorem tile0090 : Checked
    (route [8, 2, 11, 13, 8, 3, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0f0d0f0c0f0f0f0c0c170c0f0f0c0f170c0f0f090f0f0c090f0b0c0c17170a0f0c0c0f0d0d0e08,
    0x090f0b170f0c170c0e0f0f090f0f09170c0e170b0f0d0f0a0f0d0f0d0d170c0f0b0c1f0f0f090f0c,
    0x090d0f0b0c0c0f1f0c170f0f0c090f0b0f170c0f0f08170b090f0b0c0c170d170a0f0d0f0d0d1717,
    0x010f0f0f090c171f1f0f0b090d0f0b1f17170c0f170e170b]) (n := 45)
  decide +kernel

/-- 19 leaves below this path. -/
theorem tile0097 : Checked
    (route [4, 6, 8, 10, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0a170b0f0f09170b09170c171709170f090b170c170d0f0a0f0d0f0d0d0f0c0f0f0908]) (n := 45)
  decide +kernel

/-- 32 leaves below this path. -/
theorem tile0130 : Checked
    (route [11, 12, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x081f17080b090c0a0d0c170f09170f17270c0d171f0c090a271709090c171f0f090f0b0c27090b09,
    0x01171f0c17270a2f1f091f1f091f1f17080a1f0817170b17]) (n := 45)
  decide +kernel

/-- 10 leaves below this path. -/
theorem tile0187 : Checked
    (route [5, 6, 3, 2, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x012f1f0c1f0d170f09170c0d171f0d0a270f0d0c]) (n := 45)
  decide +kernel

/-- 46 leaves below this path. -/
theorem tile0213 : Checked
    (route [7, 10, 12, 4, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170c0d1f170c1f0f0d0a1f0c1f170c170b270f0d0a1f0c091f170c0b1717090f0b270c0e0d0e270c,
    0x0f0f0f170c0d08080f17080f0d0f0a0f0a0d1f0c1f1f081f0b0f17080f0d0a1f0c090e0d1f0b0f0f,
    0x010f17170c0d371f0a170c0f]) (n := 45)
  decide +kernel

/-- 41 leaves below this path. -/
theorem tile0272 : Checked
    (route [2, 10, 5, 6, 13, 3, 4, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0d081f0f0f170c170d0e0f0a0d0c17170c170f0f080f0f0809170c0e0b08170f080f0c0c090f0d,
    0x0f170c0f0d0d0f0f090f0c1f0f0f080f080c0f170a0f170a0b0c0e0817170b17080f0c0c0f0f0f0f,
    0x010f]) (n := 45)
  decide +kernel

/-- 41 leaves below this path. -/
theorem tile0329 : Checked
    (route [6, 12, 9, 4, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170e0b2f0b0c090d0f17170c170e0d170c1f170c170b1f170c170b091f0c170f0c170c0e0d1f0b0c,
    0x1f17171709080c0d4f17170c1717090f0e1f170b0f0e0c0d170f0c0b0c2f17170c170f0c0917170c,
    0x010f]) (n := 45)
  decide +kernel

/-- 11 leaves below this path. -/
theorem tile0338 : Checked
    (route [11, 12, 2, 11, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01172727091f1f1f17080a0d1f17081f17080b090c0d]) (n := 45)
  decide +kernel

/-- 75 leaves below this path. -/
theorem tile0416 : Checked
    (route [9, 0, 11, 13, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170f0d0f0d170d0c170f0d1717090d0a0d1f0f0c0f170a0f0c0b1f0f0c0f0d0f0d0f0d0f0a0d0c09,
    0x0f0c0f0b0b1f0f0c0f0a0f0d0f0d0f0a0d0c0f170c1f1f1f17091f17090c0d0a0b27170d1f17090d,
    0x0b0c090a0b0d0f0f0c17170c1f0a0b170d0f0d0f0f17090d0f0c0d170f0d0a0d170f090f0c0f170a,
    0x01170f17080a0f170a171f0a0c1f1f0c171f0a1f0f0b0c2708171f0a1f0f]) (n := 45)
  decide +kernel

/-- 33 leaves below this path. -/
theorem tile0462 : Checked
    (route [8, 9, 7, 10, 1, 2, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x171f09080f0f0b17080c0d171f170c0d0a17170d1f170c0d0f0f080a0c1f1f170d170f0c0c0e0c0e,
    0x01170f0d170f0b17080d0f0f0d0c1f0a0f0c0f1f0d170f0f0e09]) (n := 45)
  decide +kernel

/-- 45 leaves below this path. -/
theorem tile0533 : Checked
    (route [1, 2, 11, 6, 7, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x17170d0d170f170c0d1f0c170f0c0a0d080f170f0f0c0f0d080f0a0d17170c0d1f0f0a170c0d0c0b,
    0x0c0f0c0d171f0d170f0c0d0a0f0f0f0c0d170f0f0f0a0c0d17170e0c0d0f0f0d170f0e0f0c0d0a0f,
    0x010f1708170f0c0d1f0f]) (n := 45)
  decide +kernel

/-- 79 leaves below this path. -/
theorem tile0665 : Checked
    (route [3, 9, 3, 1, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0e0c0e080f1f0c1717170a170f0c0d0d0a0f0c0f1717170c0a0c0f0f0a170f0c0f0f0c0c0e0c0e09,
    0x0c0e0c0e0f1f0c1f0f0c170f0f0a0a170c0d0a0f0c171f170f0b1f0c0a0c0f0f0a0f170a0f0f0c0c,
    0x0a0f170c0f0b27170c0f0f0a0f0f0a0c17170a090d0a0c17170a0f0c170f0f0b1f0a0d170f0f0a0c,
    0x011717170f0f0c0d0c0d0f1f0a0f0c17170a170f0f0c0a1f0c0e0d0a0f0f090c0f0f0f0a0f0b]) (n := 45)
  decide +kernel

/-- 62 leaves below this path. -/
theorem tile0766 : Checked
    (route [4, 11, 9, 1, 6, 0, 8, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x08170c0b0d0f0f0817092f0f0f080c0b0e17170f0f0c170e0b0e0c1717170c0e170f0c0c0a09080d,
    0x0f0e0c0e17170f0c0e0a1f17170c170e0f0f080a0e0c091f1f170c0e170a170f0c0c170f0f090f0f,
    0x171f170e0e1f0c0d170f0f0c0e170a0f0f080c0f1f0f0c0f0f080f0c080d0f170f170b090d0f0f08,
    0x010f170d]) (n := 45)
  decide +kernel

/-- 11 leaves below this path. -/
theorem tile0841 : Checked
    (route [1, 4, 1, 2, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x01171717170f0b0f0e0f090b0f0d0a0c1709170f090b]) (n := 45)
  decide +kernel

/-- 5 leaves below this path. -/
theorem tile0965 : Checked
    (route [9, 1, 1, 7, 4, 11, 2]) := by
  apply checked (s := stream [
    0x010f17170e0f090a1f0b]) (n := 45)
  decide +kernel

/-- 57 leaves below this path. -/
theorem tile1013 : Checked
    (route [12, 13, 4, 2, 6, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f0c0917080a0f0c0b0b0f0f0c0f0f0909170f0c0f170c0f0c0a1f08170f0c091f0f0c0b0b091f0c,
    0x170c0c0e0f0c0b17270c170c171f1f0f0c0c0e0f0c0b092f0f0c08170f091717170c0e170f0c0b17,
    0x010f0f1f0f090c170c0b0f0f09170a08170f0c1f170f0c17080c170c0e17270f0f08]) (n := 45)
  decide +kernel

/-- 37 leaves below this path. -/
theorem tile1101 : Checked
    (route [9, 3, 4, 7, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170c17170c090e271f0817170c090b0d0e171f0d170b1f1717081709170c0d17170c17090b0e090d,
    0x011f1f17080c2717090b171f0c091f270d170b1f170d170b1f0f0c1f0827170c0917]) (n := 45)
  decide +kernel

/-- 25 leaves below this path. -/
theorem tile1143 : Checked
    (route [3, 3, 12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x090f0b0f0d0d0a081f172f170d0d170b270f0b090c0e17171f0c17090a170b093f170c0c1f170c0b,
    0x010f170d170d171f270f]) (n := 45)
  decide +kernel

/-- 53 leaves below this path. -/
theorem tile1222 : Checked
    (route [13, 11, 5, 0, 6, 8, 2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x080c0d1f170f091717090e17170f0a17170c0e0d080b171f0d2f2f081f1f08090d2717090b0b090a,
    0x0f090b0b170f0f0817090c171708170b27090b091f170c2f1f0e1717090f0f0b0e1f170b17170b0e,
    0x011f17170f090b1f17091f1709080c0b2f171708171709090d1f]) (n := 45)
  decide +kernel

/-- 59 leaves below this path. -/
theorem tile1228 : Checked
    (route [7, 13, 8, 2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x080e0f0f0817090b0f0f08170f090b0917171708171708080e170f092f0b171f0b08090a0d0e0c0d,
    0x1f1f171f080c0d1f170c17170f090a271f09270b0c0d090a0e171f0d171717090d1f2717090f1f0b,
    0x01171709171f0c0f0f091f0c0d0f0f0a17170c091f0f0c0d0a0d1f1717090a272f1f090a2f09]) (n := 45)
  decide +kernel

/-- 27 leaves below this path. -/
theorem tile1257 : Checked
    (route [9, 0, 4, 8, 9, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170917170f0c0c080f0f0c090a17170c17092727170f0c0c17270c090e0a080e170f0c0f0f0c0909,
    0x01170f0f090f0f0f080f09170908]) (n := 45)
  decide +kernel

/-- 21 leaves below this path. -/
theorem tile1326 : Checked
    (route [13, 4, 1, 0, 2, 4, 0, 8, 11, 7, 8, 9]) := by
  apply checked (s := stream [
    0x17090f1f0d1f1f09170b0d1717091717080f1f17090e171f17090e080a17171708170b0a090e0d0a,
    0x0127]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
