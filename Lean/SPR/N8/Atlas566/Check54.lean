import SPR.N8.Atlas566.Check47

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

/-- 35 leaves below this path. -/
theorem tile0028 : Checked
    (route [9, 3, 1, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f091f0c0a080f1f0a0b0f170a0f0b09170c0f0f0a0f0c170a0d270b170f0c170b090f0f0f0b0c0c,
    0x01171717170d0f090e0a170c170f170c0f0f0a0d1f090a0e170f170f0d0a]) (n := 45)
  decide +kernel

/-- 6 leaves below this path. -/
theorem tile0039 : Checked
    (route [3, 1, 11, 12, 11, 6, 3, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01170f1708170d0a170c0f0b]) (n := 45)
  decide +kernel

/-- 65 leaves below this path. -/
theorem tile0046 : Checked
    (route [13, 3, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f0d0a170b08170c170f0b0f090f0f0d0f0f0d090a170c0f170a0f0c0b0908170b170c170d0f0c,
    0x0f0d0a170f170f0a0d170c170b0e0f0c0b090f0f0c0f0f0f08090f0c0f0b0f0d0f0a0d0f0f0d0f0c,
    0x0f0c17170c17170c170d0f0a0f0d0f0a0d0e0f0f090f0f0f0c08170f0b090f0d0d170c170f0c0f0c,
    0x010f0f0f090f0a0d0f0b]) (n := 45)
  decide +kernel

/-- 55 leaves below this path. -/
theorem tile0112 : Checked
    (route [9, 5, 6, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170d1f0927090f0f0c0f0b170c170f0c0f0c091f0f0c090c0f0d0c09170f08170d17090f0c0f0c0c,
    0x17170c170e1f0c170f0c0b090c0f0d0c171f0c1f0d171f0c170c0f0d0f080c08171f0c2717080d17,
    0x0117270c1f170c0d270f0f0c170b27090c17170c170e0f0b170f0c0f0b0c]) (n := 45)
  decide +kernel

/-- 13 leaves below this path. -/
theorem tile0124 : Checked
    (route [3, 4, 12, 7, 8, 9, 5, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f1717170c0e0a170d270f0d0b170f0c17090f0b170d09170c]) (n := 45)
  decide +kernel

/-- 8 leaves below this path. -/
theorem tile0218 : Checked
    (route [12, 10, 2, 4, 12, 0, 11, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0f170f0f0f0f0a0c08090d0d08]) (n := 45)
  decide +kernel

/-- 58 leaves below this path. -/
theorem tile0233 : Checked
    (route [11, 11, 12, 8, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x171708170f08090b0b0f0f09171f270a0d0c1f17090b0e090f1717170f0d0f0a0d08080f0d0a0c0d,
    0x0f0f170f0a080f0d080d0f0f1f08080f0f170d17170a0808170d0d0f0f170d080f170d0f0f080808,
    0x011f171f1f0f0d0f0a0d080f1f08170f1f08170d080d0f0f0f170808080f0d0a090f1f08]) (n := 45)
  decide +kernel

/-- 28 leaves below this path. -/
theorem tile0241 : Checked
    (route [12, 11, 6, 3, 4, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c0a0b090d080f0f0f0f0f0a080f0f0f0a0f0e080b0d08170f0f080a17170c0f17080a0b090c0d,
    0x010f0f0f0f0f0f170a0908170f0f090f]) (n := 45)
  decide +kernel

/-- 36 leaves below this path. -/
theorem tile0260 : Checked
    (route [13, 12, 5, 13, 3, 12, 4, 7, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0a090f0f0c17170b08170c0f0f0f0b17080e0f170b09170c090f170f09080f0d0f0d0f0a0a170c0b,
    0x011f0f0f08170c0b0f0c0f0f0f0c0f0c080f0a0a0f0f0c0f0c0f0f080f0c0f0a]) (n := 45)
  decide +kernel

/-- 41 leaves below this path. -/
theorem tile0370 : Checked
    (route [10, 4, 12, 4, 3, 8, 7, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170c0f171709080d0b0d0a0f0f08170f0c0f0f08170c0b0d1717080f0f08170c0f17080d0d0a0c0e,
    0x0f080f0f0c0f0c0f0f0f0a0f0d0d0f0c0a0e1f17171f0c0f170c090d0b0f17080f0f0817090f0f08,
    0x010f]) (n := 45)
  decide +kernel

/-- 65 leaves below this path. -/
theorem tile0378 : Checked
    (route [3, 5, 4, 6, 12, 4, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c090b1717080f0f0c0e0c171708170c0f0f08170c09171709170c0b17170c0e171708170e0c0a09,
    0x0e170c0b0d17170c0e0a1f1f081717080a17170c170e0e0c0f0f081f0c1f170c090f0f08170c1f17,
    0x081f0c0f0f08170c0927170e170c0b0d17170c0e17170c17170c09171708170c171708170c091f17,
    0x0117170c17170c0b1717]) (n := 45)
  decide +kernel

/-- 13 leaves below this path. -/
theorem tile0399 : Checked
    (route [13, 5, 13, 4, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01170f080f0c17170b0f0d0a0f170a170c091f17092f0a170c0b]) (n := 45)
  decide +kernel

/-- 46 leaves below this path. -/
theorem tile0527 : Checked
    (route [10, 9, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0e0c17170d0d0c0b0f170c0f0f0c0f170c1f0a1f170a0d0d0b0f0f170c17170c0c0b1f0f0d0d0c09,
    0x1f17080b171f0d0a1f170d0c0d170f0f080c0f0f0a0f0f0c0f170c0f0f0a0c17170c0f0f0a0c080b,
    0x010f170c17170c0c17170c1f]) (n := 45)
  decide +kernel

/-- 75 leaves below this path. -/
theorem tile0672 : Checked
    (route [9, 0, 8, 2, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c0f0c0d1f170c170c0d0f170d170f0d091717090c0a080b170f0d170f0d1f0d17170c0c0e0c0e,
    0x0c0d170f0c0a0f0f0d0f0f0c0d170f0c0a09170f0f0c0d0f0f0a0f0d091717090a0c1717170c0d0f,
    0x170c0f0f0f0c0d17170d0f0a091f170d170a0c0f1f0d170f0c0d1f0f0c0d170f0d170c0a08171717,
    0x010f17090f0d17170f090f0a0b0f0c0d0f0f0c0f0d0f0a0f0d1f0f0a0d08]) (n := 45)
  decide +kernel

/-- 35 leaves below this path. -/
theorem tile0689 : Checked
    (route [13, 3, 4, 11, 6, 8, 7, 9, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170c09171f0f090c0b170f170b0e170c170f090f0c0a1f0f0a170c081f170a170c170f0a08090a0d,
    0x011717170a0d1717170d0a09171f0f090a3f1f090a0d0f270a170f080c0f]) (n := 45)
  decide +kernel

/-- 2 leaves below this path. -/
theorem tile0761 : Checked
    (route [4, 9, 8, 7, 13, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x010f1f0d]) (n := 45)
  decide +kernel

/-- 54 leaves below this path. -/
theorem tile0801 : Checked
    (route [10, 5, 0, 2, 4, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f08090e0a0b1717170c0e170f090f0c170f0e1f09170f0e17090c0e1f0f0f080f0f08090e0a0b09,
    0x0c090f170c0f0f0a09081f170e0f0f0c090f0f0e1709080c0e1f17090f0c0f0f080f0f08080f0f08,
    0x011f170f091f0c0e170f0f080e0a170f0c17082709170c0f170c0f0f]) (n := 45)
  decide +kernel

/-- 77 leaves below this path. -/
theorem tile0815 : Checked
    (route [8, 0, 10, 11, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f09170f0d0f0d0d0f170d170f09170a0f170c0f170c080f170c170e090f0f0817090a0b0d0c0e0a,
    0x0a0c1717170d0c0f1f0c091f0f0c170f0c080f0f0a1708090c1717081f090f0f0817090c0a0b0d0f,
    0x170f09170b0a0c0e1f0f0f080f0f08090a170f0b0e0d0d0c0f0f17170c0d170c0d1f0f090f0f0817,
    0x01172717091f0b0a171f0f0b0f170c170b0e0d1f1f1709170b170f09170b0c0a2717]) (n := 45)
  decide +kernel

/-- 17 leaves below this path. -/
theorem tile0934 : Checked
    (route [3, 3, 1, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x011f0f090f0f0a0c0f0f0f0c0a090f0f17080a171f0a0c0f170c090e170f0f090a0b]) (n := 45)
  decide +kernel

/-- 54 leaves below this path. -/
theorem tile0947 : Checked
    (route [1, 7, 9, 4, 8, 0, 8, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0d1f1f0c1f170b170d090f0f0f0c090a0d0f1f0817170d0f0d0f0a0d1f170f170c090d1f0a0d0c0a,
    0x0a0d0b17270d2f0b1f170b09171f0d171f0c0d270f0b17170d170b0c090a0d0c1717171f0d0b1f0a,
    0x01272717091f0f0b170917170d170b27090c0a0d1717170f170d1709]) (n := 45)
  decide +kernel

/-- 60 leaves below this path. -/
theorem tile1028 : Checked
    (route [4, 11, 13, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x1f17170c170d1f170d0b0b17171f0f0d0a0b09090f170a170c0f170d0d17170c0f0f0a0d09080a0d,
    0x1f170b0b17170c09090f0f0f0a170c170f090d0b1f17091f0d1f0f0d0c270d27170d170f0d090b0b,
    0x0117170c3717091f17090c0a1717170a170c1f170c0b0b171f1f170c0a0b090f170c1f17090d0817]) (n := 45)
  decide +kernel

/-- 59 leaves below this path. -/
theorem tile1230 : Checked
    (route [3, 6, 8, 9, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x080b082f170927170908090b1f1f3f1f09271709081f170f09080e0d0c171f1708170e0c1f090b09,
    0x0e0a1f170e17091f17091f1708170b270917170e1f090e0d0a080c0d171f170e0c171f170e0c170f,
    0x011727171717080a0c0d17271709271709080a2717091f1f1f081f0b171708090d1717081f09]) (n := 45)
  decide +kernel

/-- 39 leaves below this path. -/
theorem tile1289 : Checked
    (route [8, 11, 5, 7, 11, 1, 6, 2, 0, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0e0c1f0f1709172709080d170f0f0c090f0f0817170c09080e0f1708170f0f0c170f0c080d0e0c0a,
    0x011f1717080f170f0b0a090d170f091f2708271f0b090d0e171f1f090d170f0c171f0837090d]) (n := 45)
  decide +kernel

/-- 24 leaves below this path. -/
theorem tile1306 : Checked
    (route [12, 11, 6, 2, 1, 7, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0d1f0c270f171f080d0e1717170e0e0c090d17170f0c0d0f170f0c0d1f0f170d0f0f0d0c0e08090c,
    0x010f170d0f17170e]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
