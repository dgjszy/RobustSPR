import SPR.N8.Atlas566.Check45

/-!
# Kernel checks for 949 leaves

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

/-- 42 leaves below this path. -/
theorem tile0049 : Checked
    (route [4, 12, 11, 6, 3, 1, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f08170b0f0d0d170c0f0f0c0f0d0a0f0f0a170b170c081f170a1f0b170c0f0f0a0f0c0809170c0b,
    0x1f0f0c0f0c0b0f17090f0d0a17170a0c0f0f0c170f0d0a170c08170f0c170f0d0a0f0f0a0c090f0f,
    0x010f0f0c]) (n := 45)
  decide +kernel

/-- 28 leaves below this path. -/
theorem tile0091 : Checked
    (route [4, 1, 9, 11, 13, 8, 3, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170b17170a0f0b170f0c170b170c0f0f0a0f0b080e1f0f090f0b0f080f0c09170b170d0f0d0d170c,
    0x010f0f0f0c0e1708170c170f0c0f0b09]) (n := 45)
  decide +kernel

/-- 79 leaves below this path. -/
theorem tile0131 : Checked
    (route [1, 5, 10, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0c0b17170c0f0f0c0c0f0d0a090b170d0c170f090f0f0b0f0f0b0a0f0f0b090f0c0b0f0d170c0c,
    0x170b0f0c170d0c0b171f0c1f0f0f080f090c170d0f0f0a0f0d0f0c0c0b0f0d0a1f1f0f0d0f0f090f,
    0x0c0f0d0a0b090f0f170a0f0f09090b0f170a17090c17170d0d081f0f091f1f0c171f0f090c170d0f,
    0x010f0f0d0f0f0c171f0c0c0f0f0d0d0f0f0f0c0c170d0f0d0a0b0f0f0c170f0f0c0c1f0d1f27]) (n := 45)
  decide +kernel

/-- 67 leaves below this path. -/
theorem tile0166 : Checked
    (route [13, 5, 0, 8, 4, 12, 10, 11, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0a1f1f0b090f0f0a0f0b0c080e1f1f170c170b0e170c0b171f0f0c08170d0f0d0f0d0f0a0f0a0d0a,
    0x09170c0e0d17080f0c0f0f0f0f0a170b080d170f0b0c0f17170c0f0f0c0b0d170f0b0c091f170f0b,
    0x0f0f0c090c1717170c0a0b1f1f0f0c0c0f0f0c0f090b080e0f0f17170c0a17090a170b0b0f0f0f17,
    0x0117170f0b170c0a170f09170f0c]) (n := 45)
  decide +kernel

/-- 24 leaves below this path. -/
theorem tile0199 : Checked
    (route [10, 2, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d1f171f0c0f0d0d170f0f0c0c0f0f0c0f0d0f0a0d0c0e0b17170c0f0f0c1f1f0c1f1f0c0c0b0e09,
    0x010f170c0f0f0c0f]) (n := 45)
  decide +kernel

/-- 3 leaves below this path. -/
theorem tile0265 : Checked
    (route [5, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0127170d1f0c]) (n := 45)
  decide +kernel

/-- 33 leaves below this path. -/
theorem tile0314 : Checked
    (route [6, 5, 4, 12, 10, 11, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1717270f0d0d0a0f170f17080d0a170b090b0a0c27170f170c170d0d172f0c090c172717090c0b09,
    0x01171f17091f0b0a1f1f1709171717080c170f0f080c091f0d0d]) (n := 45)
  decide +kernel

/-- 33 leaves below this path. -/
theorem tile0406 : Checked
    (route [2, 8, 3, 13, 5, 11, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0f0f080f0f0f0f0809080f0d0f0a0d0f0f08170c17170c0b0f0f08170c17170c0b090c080e0f0d,
    0x010f0f0f0c0f0d0d17170f0c0f0f0d0a0e170c080f0f0f0c0f0d]) (n := 45)
  decide +kernel

/-- 13 leaves below this path. -/
theorem tile0412 : Checked
    (route [11, 12, 11, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f17170a17170a09170f17080f0a0d172717170d0a0b090c0d]) (n := 45)
  decide +kernel

/-- 6 leaves below this path. -/
theorem tile0583 : Checked
    (route [4, 9, 13, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011717090f0c0f0c0f0b0f0d]) (n := 45)
  decide +kernel

/-- 73 leaves below this path. -/
theorem tile0694 : Checked
    (route [11, 13, 8, 7, 9, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0817090d1f0f170a0f0c17170c0b0d0f170f080a090b1f27170f091708170f08090d0b0a0e0c0d,
    0x17090e1f17090f0f0f080a0f0f080a171f0f170c17080e0a0b1f170f0c170d0a090e0c1f170a1717,
    0x170a0c0b0f170b270a271717170c0d171f0d090a0f170a0f0b270a0c0e1f0f0a0c0d0f0f0a0f1f0a,
    0x01171f17090c270f0c0c1f0f0b0f0f0f0a0817170a170d090a17]) (n := 45)
  decide +kernel

/-- 65 leaves below this path. -/
theorem tile0713 : Checked
    (route [1, 2, 4, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x091f0b1f091f17090c170f0c0f1f0b090f0f090c0a170f09170b170c080d27270f0f0c0c0e0c0e0b,
    0x170c170f0a0f0c170827090d17170f0f0c0c0e0c0e0b171717090f0c17080d0f0c171f0a170c1f0f,
    0x0c0f0f0a0f0f0c0c090e170f0d170f0a0f0d0f0f0c0c1f0f0d0f0f090c090e08171f0d0f0c1f1f0a,
    0x010f0f090f0f080f0f0c]) (n := 45)
  decide +kernel

/-- 47 leaves below this path. -/
theorem tile0724 : Checked
    (route [0, 10, 1, 9, 4, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0908170f17170c080e0c0d17170c1f0f0f0a0c1f0d0b1f0a270d0d170f0a0f0f0b170a1f0c0b0d09,
    0x0d0d27171709170a1f0f0a0c0e0d0f1717270e0d0b17170f080e0a17171708170a0e0c0d0f0f0f17,
    0x010f0f0f0f080c0f0f1f0908170a]) (n := 45)
  decide +kernel

/-- 54 leaves below this path. -/
theorem tile0755 : Checked
    (route [1, 11, 11, 0, 13, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0a0d1f0f17090f0f0a0d170f090d0a171f0f170a170c0f0f0c0b0e1717170f0c0a0e090a0d370b0b,
    0x171f0f0b17090a2717170f0f0b0a0d0f170a090e0c171f0f170d0f0c1f0a0b0e0f170f0c0f0a0b09,
    0x011717170d0a17171f0c0a0f0f091717090d0a1f1f0f090a1f0a0d0b]) (n := 45)
  decide +kernel

/-- 42 leaves below this path. -/
theorem tile0879 : Checked
    (route [7, 8, 4, 5, 9, 4, 7, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x2f1f0b170e0e090b17170c17170c27090b170d0f0f0f0e0f0c0d0d17170f0f08170a0b090f0e0e0a,
    0x0f0e0c0f1f0c090b1f1f170a0d1f27170b0d170b0d17170c0f0e0e17170c270b1f1f170c0d170b0d,
    0x010f0f0f]) (n := 45)
  decide +kernel

/-- 70 leaves below this path. -/
theorem tile0998 : Checked
    (route [3, 7, 2, 1, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170a170b1f09170c170d0a170d0f0d0d170c170b0f0f0c0c1f170c0f090f0b170c0f0f0a0c090e0c,
    0x17090c0a1709170b0b0c170f170f0d0f090a0f0b0c092717090f0c0f0c17270f09170b170c0a2717,
    0x0a0f1f0f090a170d1f0d1f171f0a170d0c170d1f0d1f270f0d0f0d0c0b172f0f0d0c090e0d171727,
    0x01171f1708170b17090a171727170b0c27082709]) (n := 45)
  decide +kernel

/-- 57 leaves below this path. -/
theorem tile1053 : Checked
    (route [1, 6, 11, 10, 5, 7, 13, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x17170d0a080f17170d0a27080917170d37081717170d0a090b1717081717081f0b170d0d170c0c0b,
    0x170f08170b1f0f0b170a0f0d0d1f0c171f170b0e170c0f170f090e270b170c0f0d0d080c1f170d0f,
    0x01171f0c27092f170f09170a0a0f0d0d17170f0d0c1f171f0d0c0b17172f0c0a0908]) (n := 45)
  decide +kernel

/-- 40 leaves below this path. -/
theorem tile1132 : Checked
    (route [1, 0, 8, 10, 2, 1, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0e0b0c0c171f1f170d0c0a1f1f0a170d170a0f0d1f0d0c0d1f170f0a0f0d0d170c0f0c0f0c0c0b0e,
    0x011717170a170c0b170c0f0f170a0b1f170c0c1f0f0c0f0c0c271717270c0a0f0f0c1f170f0c170c]) (n := 45)
  decide +kernel

/-- 29 leaves below this path. -/
theorem tile1189 : Checked
    (route [1, 7, 10, 8, 6, 9, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x1708170c0c0e0b0c27170c1f0f0a1f17092717080a0b0f170b0c0d171f0d0c0d17170d0f0c0f0c0c,
    0x0117270c0f1f0c170f0c0f0c1f1717080c17]) (n := 45)
  decide +kernel

/-- 52 leaves below this path. -/
theorem tile1216 : Checked
    (route [11, 5, 6, 1, 2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x1717081709170b0a0b090f0f1f0f0f0c080b0b170f09170f09170e081f0f090b0b0f1f170d0b090e,
    0x0f0f0b080e080b0f1f0f090f0b0a1f09170f0f170c0f090a0d082f0f090b0b0a170f0f0e27080b17,
    0x011717082f17090b0f0f081f17092717090e1717080f0f0c]) (n := 45)
  decide +kernel

/-- 47 leaves below this path. -/
theorem tile1218 : Checked
    (route [13, 1, 2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x17090d0a1f0f092f1f090a1f270b0f0f09170817080a17170f080a091f0f080f0b17090b0d0e0c0d,
    0x090d0a0b171f0f0b17090a1f1f0817091f1f0f090c1f0b17270e1f0b082f170b090a0e170f091717,
    0x0117270c1f271f17270c2f0b0e27]) (n := 45)
  decide +kernel

/-- 18 leaves below this path. -/
theorem tile1262 : Checked
    (route [11, 8, 9, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x01170f17080f0f0f0f0817090c0b081f3f0e17092717171f080c0e1709080b0c1f170b09]) (n := 45)
  decide +kernel

/-- 11 leaves below this path. -/
theorem tile1311 : Checked
    (route [13, 8, 7, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x01171f170f0f080f0f08090f17080a0e170c0d0e0f0c]) (n := 45)
  decide +kernel

/-- 16 leaves below this path. -/
theorem tile1335 : Checked
    (route [11, 0, 8, 11, 7, 8, 9]) := by
  apply checked (s := stream [
    0x011717090f0f0c170f17090f0f170a080c0a080f1717090f1f17090a080a090c]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
