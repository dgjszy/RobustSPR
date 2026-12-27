import SPR.N8.Atlas566.Check19

/-!
# Kernel checks for 971 leaves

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

/-- 2 leaves below this path. -/
theorem tile0055 : Checked
    (route [4, 3, 6, 8, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f0f0c]) (n := 45)
  decide +kernel

/-- 86 leaves below this path. -/
theorem tile0099 : Checked
    (route [8, 11, 6, 8, 10, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f080f0f0c0a17170c0b0917170a0f08170b17170a1708170b090c0b0f0d0f0f09080c0c270d0d,
    0x0d0a0f0f0f080a171f0c0b090c170d0b170f1f0a0f170a0c1f170c090b0f0f08170b0f0f0c170b0a,
    0x0f0c080c0f0f090f0f0f0817170d0c0b0c0f0f0d17090f170a0f0f080f0f0d0a0917170b0f0f0b0f,
    0x0a0f0f0c090b0c17170f0f0c0a0f0f0a090b0f0f0a170b0f0f0a170b090f0f0a0f0b17080c0b0c17,
    0x010f0f0c0f0f090f0f090f0f]) (n := 45)
  decide +kernel

/-- 66 leaves below this path. -/
theorem tile0138 : Checked
    (route [8, 3, 4, 12, 7, 11, 13, 3, 8, 5, 10, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0b0f0f0a0f0c08170f0c170f080b170c1f081f0d0a0c0e1717170c0f0a080f0d0f0d0f0a0f0a0d,
    0x0c17170c090b0f0f0c170d1f0f0d0917170c0f170c091f0d0b0a0c0f0f08170c170c0f0f080f0c0f,
    0x170c170f0c0f170f0f080c0e170c0b0f0c170d0a170f09170f090f170d0f0f08090c0a1f1709171f,
    0x010f0f0c170f0c0f0f0c090b]) (n := 45)
  decide +kernel

/-- 15 leaves below this path. -/
theorem tile0153 : Checked
    (route [5, 10, 1, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0117170a17170a0f0c0c0f0f0c0a0f0f0c0d1f0d170f0c0d17170c0f0c0a]) (n := 45)
  decide +kernel

/-- 85 leaves below this path. -/
theorem tile0264 : Checked
    (route [12, 11, 7, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x081f1f090f0f170c08170f0f080c091f0f0d0a0b090c0e170f1f0908170d0f0a0f0d0f0a0d0b0d0c,
    0x1717170f0f0a080e0b0d0c0809090f17170d090f0d0a0b170f0f17090f0a0d080f0f0f1f090f0a0d,
    0x080f17080f0f0d0f0a0a09170f170f0f0f090f0a080c0d08170f170f0f170c080c0d080f170d170f,
    0x0f0a0d0817170f0f0909080f0a170d0f0a0d0b0d0f0f0f170a080d17170a0f0f0d090f0f1f0f0a0d,
    0x01171f17091f170f1709]) (n := 45)
  decide +kernel

/-- 50 leaves below this path. -/
theorem tile0322 : Checked
    (route [6, 12, 2, 4, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x27170e170c1f0b0f0f0c0e090d170b0c0f17170f0e08170c0d171709170c1f0e170b1f0c0d170b0c,
    0x0b1f0f0b0f0f08170b170e0c17170c0b090d0f0f0f17170c170e0d080d0f1708170c170b0f0f0c0e,
    0x010f0f0f09080f0b170f0b0f0f08170b0c0f0f08]) (n := 45)
  decide +kernel

/-- 38 leaves below this path. -/
theorem tile0339 : Checked
    (route [5, 9, 11, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1f0b0c171f08170d170b0a170d170d171717080d170c0d1f1f08170e170b1f170d0f0d170d0c0e09,
    0x011f270f0d0c170a170d170d0f270d0f0c0d1f2f0c1f0a170d0f0d1f0f0c0d081f1f1708]) (n := 45)
  decide +kernel

/-- 36 leaves below this path. -/
theorem tile0404 : Checked
    (route [2, 1, 3, 13, 5, 11, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x080a1f09170f0c170f0c090c17170c0f0f080f0d0a0f0f0c170f0c0a09171709170c0c0b080e0f0d,
    0x010f0f0f0d0d1f0c0f0f0a0f090f0c080f170c0f0f170c0c170d0f0a0d170f0f]) (n := 45)
  decide +kernel

/-- 13 leaves below this path. -/
theorem tile0445 : Checked
    (route [4, 6, 8, 9, 3, 8, 10, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0117170f0d0d0f0c1f170a170c0f0f0c0c1f170c0f0f0c0c0b0e]) (n := 45)
  decide +kernel

/-- 10 leaves below this path. -/
theorem tile0473 : Checked
    (route [4, 6, 7, 2, 3, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0f090d17170a171f091f0c0d0f0f0c0c0e]) (n := 45)
  decide +kernel

/-- 50 leaves below this path. -/
theorem tile0492 : Checked
    (route [1, 12, 11, 2, 11, 6, 3, 0, 1, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0d0a0f17170908170d271f0f0d0a1f170d090f0f170f0a0d080f17170c0809170d0b0c0e0d0c0b,
    0x080f0d0a0d0f0f0f17090d0817170c170f0f0d0f0f0d0b0c271f0b080e0f0f0d0f17170908170d08,
    0x0117170c17171f0c2717270a0c0e0d0c17170f27]) (n := 45)
  decide +kernel

/-- 7 leaves below this path. -/
theorem tile0543 : Checked
    (route [10, 9, 11, 13, 7, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01170f0f0c0f0f080d0b170f0d09]) (n := 45)
  decide +kernel

/-- 63 leaves below this path. -/
theorem tile0555 : Checked
    (route [13, 9, 3, 12, 4, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0f17081f0c1f170c0b170d1f0f0d270c0f170f0c0a0b090e0f170f0c0a0f0b0b170d0d09270c08,
    0x1f0c090e170f0f0c170c08170d0a170d0f0d0d0f17171717170c0e080d17170c0f0b0b0d170f0917,
    0x0c090d170c0d17170f09091f0a170d170c170d0d0f171717170c170b080d0d170f0c1f17170c081f,
    0x010f0f170f17]) (n := 45)
  decide +kernel

/-- 24 leaves below this path. -/
theorem tile0608 : Checked
    (route [8, 11, 9, 13, 7, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c090f0f080c0e0d0f0f0d0c0f0f0c0f0f0c0d170d0f170f0c1717170c170a0d170c090e0f0c0d08,
    0x010f0f0d0f0f1717]) (n := 45)
  decide +kernel

/-- 25 leaves below this path. -/
theorem tile0676 : Checked
    (route [3, 6, 1, 0, 9, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f1f0c0f1f0a0f0c0f170d0d0a170f0d170b17091f1f0d0c0e0c17170a0f170a170c0f1f0c0c0e0c,
    0x011717172f0a17090c0a]) (n := 45)
  decide +kernel

/-- 19 leaves below this path. -/
theorem tile0848 : Checked
    (route [0, 3, 4, 1, 9, 0, 0, 8, 2, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x01171f0a17091f2717090f0d0d0c1f17170b091f1f0a170f0a170b090c0a1f17170a0f0b0c09]) (n := 45)
  decide +kernel

/-- 45 leaves below this path. -/
theorem tile0964 : Checked
    (route [10, 2, 1, 1, 7, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0d090f0f0d0f170a09080c0f0f0f0e0c0d0b0f0f0f090a271f17090f0d0a0b091f0f0e0f090d0a0b,
    0x0f090a17171f170e0c0a0b0f0f0f0a0c0f0d0d1f0f0f0a0d090f170f170a090c0f0d0f0f090f1717,
    0x012717170a17090a0f0f]) (n := 45)
  decide +kernel

/-- 51 leaves below this path. -/
theorem tile1014 : Checked
    (route [1, 11, 2, 6, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f0c171f0c0c1f0f0c0d0a171f0d27170d0c0917170d270f0d0c1f170f0d0c090f1f0c090b0b0d0c,
    0x0b0d1f171717090b0c170f0f0c2f170a170c0d0b170f17170d0d1f0c0b09171f0c1f1708170c0d0f,
    0x011f0f0f09170f0f0f170b17090d0c2f17090b0a1f09]) (n := 45)
  decide +kernel

/-- 56 leaves below this path. -/
theorem tile1058 : Checked
    (route [0, 9, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x17090b17170c171708170b170c17170c0e0d17170c0b170f0c171708170e170c0d1f0b09170c0c0e,
    0x0c1709170b170c090e0d170f090f0c0b27171f271f090c0d2f17090b171f17090d090c1f17091709,
    0x012f170c170f0c17170f0c0c1f08171f0c1708092f17081f0b1f090b1f0c1717]) (n := 45)
  decide +kernel

/-- 65 leaves below this path. -/
theorem tile1105 : Checked
    (route [10, 11, 7, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f08170a0c0e2f17171f17090d0e0a1717081f0917170f09170f09080d0a1f0f0e0e0e0b090c0d0b,
    0x0e0d0a1f0f091f1709271f09080b0f0f0f09170e0d0f1f170c0d080a171f08170e0e0e0f0f0a0f0f,
    0x171f17080a171f1709170e0c0e0b0f27170f090e0b091737172f0d0c0e1f170f1717090b170f0a08,
    0x010f0f080f091f270c1f]) (n := 45)
  decide +kernel

/-- 33 leaves below this path. -/
theorem tile1150 : Checked
    (route [12, 13, 10, 3, 12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170c080d170f0f1f080d0e0b0c0d1f0c0a17170c0f170f0f0f0c170b0a0c170f0b0b0d1f0c0a0908,
    0x010f0f0c1f1f0f0b09171f09170c0c0d1f1f170c0a0f1f0f1717]) (n := 45)
  decide +kernel

/-- 40 leaves below this path. -/
theorem tile1224 : Checked
    (route [6, 4, 7, 6, 8, 2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x08170f0c08170e0a0f0f08170f090f0f09081f0e1f17080a0b2727081f1708091f17090b0b090d0d,
    0x0117171f0d0f17090d0d0f0f0c0f17091f0c0d0f0f0f081f080b170e171709170e2f1f09080b0f0f]) (n := 45)
  decide +kernel

/-- 29 leaves below this path. -/
theorem tile1254 : Checked
    (route [1, 2, 0, 4, 8, 9, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f0c17171f0c0c170f0c0c0e082f170f0c0c0b0e1f1f0f0f0c0c270f0f0c0c080e170f0f0c0c0b09,
    0x01170f0c270f0c17270c170f0c0c0e17170c]) (n := 45)
  decide +kernel

/-- 63 leaves below this path. -/
theorem tile1282 : Checked
    (route [7, 2, 8, 7, 1, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x1f090e080c0a0f0f080f0c0f0f090f17090c1f17091717090c0817170f0c0f0f0c0c0e0c0e0c090e,
    0x08170c0f0c0f0f0c1f170c08170f0f0c0c0c0e0e0c171709171f17090a171717090a0f1717090d1f,
    0x090f0c1717170f0f080c0d0a090e0f0c1717171709080a0f0f0f090e1f170f0f090c0e080c171717,
    0x01170f0c0f0f]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
