import SPR.N8.Atlas566.Check15

/-!
# Kernel checks for 984 leaves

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

/-- 7 leaves below this path. -/
theorem tile0006 : Checked
    (route [4, 1, 11, 3, 9, 6, 8, 0, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0117170a0f0817090f0b0f0b0f0c]) (n := 45)
  decide +kernel

/-- 74 leaves below this path. -/
theorem tile0026 : Checked
    (route [8, 9, 13, 8, 0, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0b0b170c0d170f0f0a090f0b080f0f0f0f0c080f0d0d170c0a0e09170b0f0c0f0c0b170f0d0d0e,
    0x0c090b0f0f090c0e0a0b0f0c090f270f0c1f0f0c0a0d0f0f09170a0f0b170f0f0c1f0f0c090f0f09,
    0x0f0f0d0f0f0d090f0f090f0b0c0a0b170c17170c17170c1f170c090f0f090c170f0c27170f0a170f,
    0x0117270f0b0f0c090f0c0f0f0c170f0f090c0a2717170a091f0f0b0c]) (n := 45)
  decide +kernel

/-- 60 leaves below this path. -/
theorem tile0030 : Checked
    (route [2, 3, 8, 10, 1, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0a170f0c0c17170c17170b170c0b0f0f0f0d080f0a0a17170b0f0f0c0f0a0a091f0c0b0f0d170c09,
    0x0c0b0f0f0c0f0f0d0f0c0b090f0f0d0f0d0f0a0a080f0f0f0a170b0f0c0e0c0b0f0d0f0f0c0c1717,
    0x010f170d170a0f0f0d170a090f0f0a0f0a0f0f0a09170c0c170f0a0f0d1f0f0f0a0c0f170f0a0d1f]) (n := 45)
  decide +kernel

/-- 62 leaves below this path. -/
theorem tile0057 : Checked
    (route [0, 4, 12, 11, 3, 6, 8, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0e170b0e170c0f0d0d0f0f1f0f0b080d0f0d0a17170a0f08170b170c17170a0f0b0f0d0a09170c0b,
    0x0c0c170f0f0a0f0c0b170f0c090f0f080f0c0f0d0a17170a0c090f0f0f0f0a0f0b080d17170f0c17,
    0x0f27081f0f0c0f0c0f0d0d0b270f0f080f0c0f0c0b090f0f0f080f0f080f0c080d0f0d0a1f170a17,
    0x011f170c]) (n := 45)
  decide +kernel

/-- 66 leaves below this path. -/
theorem tile0311 : Checked
    (route [8, 7, 9, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170c09170f0c0e17170c170e0b0c0e0d170f09170c1717170c0a0e1f0b0b1737170e0e170c170b0c,
    0x170b1f090a27170c0c0817271f080a1f0c0f1f0f090f0b0a170c090b0e371f09270b170f0b170c1f,
    0x080d17170f0b17080a170c1f0f0c0b171f0f0f0c0f0d0f0d0d0a0f1f0f0b0a0927170c0c17170f0c,
    0x010f0f0f170f0f17090e0c0d]) (n := 45)
  decide +kernel

/-- 40 leaves below this path. -/
theorem tile0430 : Checked
    (route [9, 3, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f0a0c0e0c0e0c17170f0b0c0f170f0f0c0c0e0c09171f0c1709171f0f0f0f0f0c0c0e0c0e0c0b,
    0x01271f0f0f0f0c0a0d2f080f0f0a0c0a171f1f0c0d090f1f0c0f0917370a1f0b1f090c0e17370f0f]) (n := 45)
  decide +kernel

/-- 56 leaves below this path. -/
theorem tile0450 : Checked
    (route [13, 8, 9, 3, 8, 10, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170a0c17170f0b170f0f090f0b0a0f0d0d0a1f0c0b0f170a0f0b0f0f0a0c0f270d0a0d080f0f0a0c,
    0x0c0f0f090f0c0c171717170c1f0b0d0a27170f090a1f0d0d170c0b1f17170c0d0f0c0d0a171f0c17,
    0x010f0f0b170f0c0c0f170c0b170f0f0a0a170c170f0f0a0c0b0d0f0f0a170f0d]) (n := 45)
  decide +kernel

/-- 11 leaves below this path. -/
theorem tile0460 : Checked
    (route [2, 7, 10, 1, 2, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f1f09170f0c0f1f0b1f0c090f170f0f0c0c0e0c0e]) (n := 45)
  decide +kernel

/-- 68 leaves below this path. -/
theorem tile0477 : Checked
    (route [13, 7, 2, 3, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c080f170917080f0c0a0e170c0f0f0a17091f1f0c2717090a0e170c0f0f0f0c0a170c0b090d170c,
    0x1f090a0d1717090f0c0c1f0f0c170a0f0f09170f0c0f170c090d0f0f090c170f0f0a0f090f0b0d17,
    0x1f171709170b170a0d0f0f0c0f0f0c0f09170b0f17090f0d0a0d081f0b091f170d170f0d0f0b0917,
    0x010f0f0c0f0f0917170d170b080f0a0d]) (n := 45)
  decide +kernel

/-- 2 leaves below this path. -/
theorem tile0488 : Checked
    (route [5, 4, 2, 11, 6, 3, 0, 1, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01170f0d]) (n := 45)
  decide +kernel

/-- 25 leaves below this path. -/
theorem tile0650 : Checked
    (route [3, 0, 13, 11, 6, 8, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0a0c0d1f17170c0d080a17170f270c0d0a090f0f0c170827170d1f0f170c0e1f080d090f0f090a0a,
    0x01270f170a170f090f17]) (n := 45)
  decide +kernel

/-- 70 leaves below this path. -/
theorem tile0652 : Checked
    (route [1, 7, 13, 11, 6, 8, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c0d17170f0f0a0c0d1f1f0f1f0e0c0d0b090f1f091f0f0c170f17090c0e0d081717170c0e0a0a0b,
    0x17271717170e0c0d170f090f0f170e0a0f0f0e09270b0c1f0f0f0f0b0a170b0c080d0a0f1f0f1f0e,
    0x0e0a0b0f170a090c0d0a0f1f0d170f0d170f1f0e0b0c0d17170d1f170f0a0c0d0917170c1f090a0a,
    0x011f1f27091f0f170a0c0d1f0f0d0f170a0f0f0f]) (n := 45)
  decide +kernel

/-- 41 leaves below this path. -/
theorem tile0686 : Checked
    (route [13, 1, 7, 9, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170c1709170f0a170d0d170c171709170f0f0c0a170c0f0f0f0a0a0f0c090e0d0a0b0f170f0a0d0c,
    0x17170d0a0f170a0f0c0c0f0f0f0a0f09170c0e1f17090a0d17170c1f170f0f0f0f0c0a0e0d0c0d17,
    0x0117]) (n := 45)
  decide +kernel

/-- 66 leaves below this path. -/
theorem tile0741 : Checked
    (route [6, 4, 9, 0, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x17170c1f0a17170c170e090d0b0f1f0d0f0f0f0c0a27080d2f0f0f0d170d080e2f1709170b0b0b09,
    0x1f170d091f17090b0b0f170d0f0f0817091f0f0f0c0f0b170f0b090d0b0d0a081f1f0c0f0f170d0d,
    0x0c27170b1f090b0f0f0b0f170b09170f0f0b0f170b090d0c0a0d1f0f0f0f08170c0d0d0f0f0d270d,
    0x010f0f170d0d0f0f090f0f08]) (n := 45)
  decide +kernel

/-- 44 leaves below this path. -/
theorem tile0780 : Checked
    (route [2, 1, 6, 2, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x1f0f0c0f0f0c0c0e0c08170f170f0f0c0c0e0c0f0f0c0f0f0f0f0c0c0e0c080f0f0f0f0808080a0b,
    0x0f270f0c0f0f0c0c0e0c0f0f0f0f0f0f0c0c0e0c090a0f0f170b09170f0f0f0b090e0c0f0f080a0f,
    0x010f170f0f0b0c09]) (n := 45)
  decide +kernel

/-- 25 leaves below this path. -/
theorem tile0784 : Checked
    (route [10, 0, 10, 9, 1, 6, 2, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0a0d170f1f170c0d0e0c0f170f0c0f0f0c0c0e0c0f17170c170a0d170f0c0c0f0f0f0f0c0c0e0c09,
    0x010f170f0f08170c0b1f]) (n := 45)
  decide +kernel

/-- 13 leaves below this path. -/
theorem tile0927 : Checked
    (route [12, 13, 9, 1, 4, 0, 4, 8, 7, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x011f2f271709080f0f0f09080f0f090f0f0d17170c09080d0a0d]) (n := 45)
  decide +kernel

/-- 65 leaves below this path. -/
theorem tile0938 : Checked
    (route [10, 1, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x1f0f0d0c0d170f0d170a170f0d090a080b0a170f0f0a170f0f0b0a0f0f0f090a0f090f0d0a0b0a09,
    0x0f0f170f0d0a0c0f0f0a0d091f0f0f0c170d170a0b1f0a170f0d0f0d170a090a0f0f170a0f090c17,
    0x170c0a17090b170d0d0a17170a1f0f0f0d0d1717170f0a0d0c1717090f0f0c0d0a0f170f0d0c0d0b,
    0x011f0f1f0b1709171717]) (n := 45)
  decide +kernel

/-- 34 leaves below this path. -/
theorem tile1051 : Checked
    (route [3, 5, 7, 13, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x1f0d0a2f0c0f2f0f090a0f0b170917170d1f0b1f09170c0a090e170f0c1709170c170f0c090b0f0c,
    0x011f27170d0a1f09170c271709170917170c170f0c0b17170c170b09]) (n := 45)
  decide +kernel

/-- 21 leaves below this path. -/
theorem tile1060 : Checked
    (route [1, 11, 7, 9, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x172f0c0d172717090a4f27171708170f08090c171f0c270f0b090b0e0c0d1727170b0f0b0c1f090b,
    0x010f]) (n := 45)
  decide +kernel

/-- 19 leaves below this path. -/
theorem tile1192 : Checked
    (route [4, 1, 6, 2, 7, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x01171f0d0f0c1f1f09170b170c1f0f0f0b1f090d0f0f0b0c171717090d1f0c080d1f0f0c0c0e]) (n := 45)
  decide +kernel

/-- 69 leaves below this path. -/
theorem tile1193 : Checked
    (route [6, 5, 11, 1, 6, 2, 7, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x090f170f090b0f0f0b0c170f0f0c1f0b0b090a171f0b0f170b090f170b1f09170f0f090d0c0a080c,
    0x0f0c17170c0b09271f091f170f09170b0b1f1f09090d0f270b37090c0a08170f0c17170c0b171f0b,
    0x1f090d0b17171f17090b0d270b0c170f0f0c0b0f170b0c1f17092f0c0b091f1709170c2f1f0c0b17,
    0x010f0f0c171f17090b0f0f0817090a0d1727]) (n := 45)
  decide +kernel

/-- 36 leaves below this path. -/
theorem tile1223 : Checked
    (route [12, 0, 6, 8, 2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0b0c171f0c1f0b09170f17090d170f170d0d170f17080d270b090c2727091717090c1f0b0d0a0b0d,
    0x010f1f0d0f0f0c171f0c0f170c091f2f17170d0a0b171f0c090c0b372f1f0927]) (n := 45)
  decide +kernel

/-- 10 leaves below this path. -/
theorem tile1330 : Checked
    (route [13, 4, 8, 0, 2, 4, 0, 8, 11, 7, 8, 9]) := by
  apply checked (s := stream [
    0x011717091f1f0908170f170d17172708090d0e0a]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
