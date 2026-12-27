import SPR.N8.Atlas566.Check10

/-!
# Kernel checks for 938 leaves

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

/-- 8 leaves below this path. -/
theorem tile0070 : Checked
    (route [7, 3, 1, 4, 12, 11, 10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0f0f0f0f0c090c080f0a0d170d]) (n := 45)
  decide +kernel

/-- 16 leaves below this path. -/
theorem tile0088 : Checked
    (route [4, 7, 1, 2, 11, 13, 8, 3, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01171717090e170c170b170f080f090f0c170b170a170d0f0d0f0d0d0f0c0f0b]) (n := 45)
  decide +kernel

/-- 26 leaves below this path. -/
theorem tile0113 : Checked
    (route [12, 6, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c17170c0f0b170f0c0c170b17080c17170c0f0f0c090f0f0c170c0f170a090f0b0c090c170f080c,
    0x01171717090c1f171709170b]) (n := 45)
  decide +kernel

/-- 31 leaves below this path. -/
theorem tile0191 : Checked
    (route [10, 7, 8, 4, 12, 6, 3, 2, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0b170c0c170f0f0c0c0f171f080f0d0d0f0f0817170f0c1f090e0f0d0d0c0b0f0f0a1f0b170c0c0a,
    0x010f170c370f0f0c0f0f08080f0f0a090c0b17170f08]) (n := 45)
  decide +kernel

/-- 5 leaves below this path. -/
theorem tile0303 : Checked
    (route [3, 13, 7, 2, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f1709170c170b0f0c]) (n := 45)
  decide +kernel

/-- 79 leaves below this path. -/
theorem tile0405 : Checked
    (route [9, 1, 3, 13, 5, 11, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x090c1f17080f0f0c1717080d0a1f1f170d0a0917170f080f0d0d170c171f0f0d0d170c090c0b080e,
    0x0a09171f0f0a0d170c17170f0a0d170c090c0b170f0d17090f0f0c0f0f080f0c0a0f0f080f0f0c0a,
    0x0f0a09170f0c1f170c0f0a0d0f0f0c170f0d0a090c0f0f0d0f170c0f0d0f0a0d171f0c0f0f0c170d,
    0x011f170c170f0c09170f0c081f170f0d0a0f170f0d0e09170c1f0f090f0c080b17170f0d0c17]) (n := 45)
  decide +kernel

/-- 62 leaves below this path. -/
theorem tile0504 : Checked
    (route [8, 12, 4, 9, 11, 3, 6, 7, 1, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f170d17170a0f0d0d2f0b0c0b0f0f170f0908081f170c170f08091f0a0f0d0d2f0c2f170c0b0c0e,
    0x0a170c1f1f0d172f0d270c080e1f0c0b170f170d09170f0d0f0f0b17090f17080a0c170d0d171f0d,
    0x0f0f080c170c0f0f0f0d0f0d0f0a0d2f0c0f0f0f090d171f0c0f17090a0f0d0d2f0c080e17171f0d,
    0x01170f0d]) (n := 45)
  decide +kernel

/-- 51 leaves below this path. -/
theorem tile0520 : Checked
    (route [4, 6, 8, 12, 4, 3, 9, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0a1f170c1f170c0a0b1f1f080c1f0d0d090f0f0f2f170b0d0d08271f09370a270b1f0d0d270c0b,
    0x0f0d0a27170c0f17080f0d0a0b1f27080c1f0d0d0f0f0f0c0f0f0f0f0a080d170c080d0f0f081717,
    0x010f0f0f0f0f171f0a0d0d08170c080d17170c17170c]) (n := 45)
  decide +kernel

/-- 41 leaves below this path. -/
theorem tile0609 : Checked
    (route [3, 3, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x09090e0c170f0f090f0f0f0c0c0c0e0c090e1f0f0f090f0c170f0f090f0c09170f0f0c0c0c0e0e0b,
    0x0f09170f170e090d0f0c171f0e0f0f0f0c0e0c171f0f170c0c0e0c0f17090f0f0f09090e17170f0f,
    0x010f]) (n := 45)
  decide +kernel

/-- 58 leaves below this path. -/
theorem tile0805 : Checked
    (route [12, 7, 2, 4, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0d0f170d0f1f170e0d270c171f170c0b1f1f0e1717090c0b0917170c17170c171f0c0b090e0d0c0e,
    0x1717171f1f0c0d17170c0e0d1717170c0b0f0f0c0e170f091f17090c170f0f090c0b17170c0e0b09,
    0x010f0f0f27170c0d0e170c0d0f0f1f170c0e0d170c0f170f170f090a270c0e0d170c0b09]) (n := 45)
  decide +kernel

/-- 76 leaves below this path. -/
theorem tile0816 : Checked
    (route [7, 10, 11, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f090d0f170e0c0d0f170f0e0c170d1f1708170f08091717090a0f17080f0a0f1f0c090e0c0d0a09,
    0x0e170f0c170e0f0a081f0f0e0f0f080f0e080f0f080a090a0d0c171717090f17270a0c0b0a0f0f0f,
    0x1717091f0c0d17170f091717090c0d0e0d171f170f0b08171f08090a17170f0b1f090a0e0f0f0c0f,
    0x010f0f0f170c0d0d170f090f170a0f0f0a09170f090d0c0f0f0817090e0d1717]) (n := 45)
  decide +kernel

/-- 50 leaves below this path. -/
theorem tile0820 : Checked
    (route [9, 7, 13, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x09170c0e0b170f0f0a0e0f0c171717090a170b0b090d0e0c0f170f0f09170f0f0b090b0d0f0c0d0c,
    0x0b17170f0f0f090a0c0a170b090e17170f090d1f27091f0f170a0f0f08090e170f090c170f0c1717,
    0x011f17090f0b1f170f17171f17090a0e0d0a0c17]) (n := 45)
  decide +kernel

/-- 21 leaves below this path. -/
theorem tile0828 : Checked
    (route [12, 4, 11, 9, 0, 6, 8, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f0c0d1717171f170c0d090e170c17170c17271f0c17170c0e0d091f1f170c0917170c0e0c0e0d,
    0x010f]) (n := 45)
  decide +kernel

/-- 47 leaves below this path. -/
theorem tile0877 : Checked
    (route [1, 4, 5, 9, 4, 7, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0b0b09171f170b0a0927170d171f0d0d1f1709170e0e1f170d1717090d08271f0d171f0d0d090a0b,
    0x0d0b0a0f0f092717170d0a0b090b17170c1f170e17170a080d17171708170b0a0b171f17080a270f,
    0x011f0f1f171f0d0c0b1f170f0f08]) (n := 45)
  decide +kernel

/-- 11 leaves below this path. -/
theorem tile0969 : Checked
    (route [9, 3, 8, 1, 7, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0117271727170b1f0e0a0c172f170b0a082f09170b0a]) (n := 45)
  decide +kernel

/-- 19 leaves below this path. -/
theorem tile0974 : Checked
    (route [10, 10, 8, 1, 7, 4, 11, 2]) := by
  apply checked (s := stream [
    0x010f0f171f080a0e1f1f170a0e170f0f090f0d0e170f090a080a171f1717090a0f0f0e0d0a09]) (n := 45)
  decide +kernel

/-- 45 leaves below this path. -/
theorem tile0981 : Checked
    (route [11, 1, 0, 8, 7, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0f170f0b0f170a0d0a090c0f0f0b170f0b170d0917170d0f0a170f17090d0f0a1717090d090c0a08,
    0x171f0f0b0f1f0a0d0a170f0f0c0d0f0a0f17090d0a09171709270f0f170a080f0f09171f090c0d0a,
    0x0117170f170c0a0c170a]) (n := 45)
  decide +kernel

/-- 37 leaves below this path. -/
theorem tile1005 : Checked
    (route [12, 6, 4, 2, 6, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170c170b0b0c17170a170c1708080f0f09170f170c0a1f090b170f091f0f0b0f0c0b0c09170f0b0c,
    0x0127171f0a1f0f0f0c170b0f0f0c090a0b0c1f171709091f170f0b170f09170b090d]) (n := 45)
  decide +kernel

/-- 31 leaves below this path. -/
theorem tile1017 : Checked
    (route [9, 3, 7, 5, 4, 8, 11, 2, 6, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0d1717080f09090b1f470c1f0d0c17171f0c0d2717090b17170c170d0c1717270c0a1f170d0c0909,
    0x011f170c17170c27091f0e2f1709170c080d1f171708]) (n := 45)
  decide +kernel

/-- 51 leaves below this path. -/
theorem tile1134 : Checked
    (route [1, 7, 8, 10, 2, 1, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x17170c0c1f17170b1f0d0c171f0b0f170c1f0f0c0c0f0f0d0d0c0a0b0f0f0b0f0c0f0d0f0c0c0e08,
    0x17170f0d0c17170c170f0a0c0f0f080d0c0a0b1f0f0f0a0f0d0f0f0a0c0e0c0e17170c0f0c0f170a,
    0x011f170d0f0c0f170a0f0f0c170d0c1f17170c170d0c]) (n := 45)
  decide +kernel

/-- 63 leaves below this path. -/
theorem tile1158 : Checked
    (route [6, 2, 3, 12, 0, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170c080d2f170c0e0d0f1f082f091f0b1f0c171709170c0e171f09170c170a0d170d0d1f0b1f0c0c,
    0x1708170d1f170c0917170e17170e090b0c17170c170d170f0c0f090b0b09170d0d0c0f1f1f0f1f09,
    0x0d171f0c09170d0d0f0f0f0f2709080d0d17270f0f172709080d170b0c08270d271f091f170d0b0f,
    0x010f1709171f]) (n := 45)
  decide +kernel

/-- 50 leaves below this path. -/
theorem tile1163 : Checked
    (route [1, 6, 4, 3, 10, 12, 0, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x080c0f0f08170c170f0a0d0f170817170c0b091f170e0c0a270d0d0b171708270a170c2f170c0b0c,
    0x080a0c0f0f0f09080f0a0d0d0f0f0f080f0f0c17170c0f1708170c0a080d0d1f17091f17090b171f,
    0x010f0f0f171f0c080d0d171f0f090a0f0f08171f]) (n := 45)
  decide +kernel

/-- 2 leaves below this path. -/
theorem tile1174 : Checked
    (route [4, 13, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x01170f0d]) (n := 45)
  decide +kernel

/-- 58 leaves below this path. -/
theorem tile1237 : Checked
    (route [6, 6, 2, 1, 4, 7, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x090d0a1f0f090e0b171717080d27092f0e2f1f090b0b0f0f0f0a170e0b1f1f17091f0e0a0b09080c,
    0x17080d090b1f0f171717080d0d0a27170b090b0f1f17090b2f1f090b090f0f0a2717090f0f0f0817,
    0x010f0f0f090f1717090a080b1f2f080b1f2717090b090f170a170f0f0c0f0f0c080d1717]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
