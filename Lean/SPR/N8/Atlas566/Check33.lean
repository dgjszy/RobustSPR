import SPR.N8.Atlas566.Check26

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

/-- 33 leaves below this path. -/
theorem tile0094 : Checked
    (route [4, 7, 8, 9, 11, 13, 8, 3, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170c0f171709170d0e0f08170b170c17170c17170c170b0917170c0f0b0c0e170b170c0f0d0f0d0d,
    0x010f1717090f0c0d0f0b17170c17170c170b170f0c0c0d0e170b]) (n := 45)
  decide +kernel

/-- 68 leaves below this path. -/
theorem tile0163 : Checked
    (route [0, 1, 4, 12, 10, 11, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0b08090c0a0d0f0f080f0c17170f080f0d0a1f0c0f170f0c0e0f0c0b0d170f09170f0c170b0c0e0b,
    0x0f0a0d17170d170f0d0b090e1f0f0b0f080f0f0a170c1717080f0d0f0a0d0e1f0f0b0f0f0a0d1f0f,
    0x170f0c0c0a17091f0f090b17170b170f0b1f0f0f080b0a1f0f0b0f0d0f0a0d0e0f17170c0a170f0a,
    0x010f1f0f0f0f0c0d1f0f0c080a0d0f17]) (n := 45)
  decide +kernel

/-- 7 leaves below this path. -/
theorem tile0171 : Checked
    (route [12, 11, 12, 10, 11, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f170f1f170f0b090d080d08]) (n := 45)
  decide +kernel

/-- 63 leaves below this path. -/
theorem tile0194 : Checked
    (route [13, 5, 3, 8, 4, 11, 12, 6, 3, 2, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1f17170a1f080c090e0f0f0c0f0f0a090f0f0c1f09170f0f0a1f080b0f17170a0b090c0e270d0a08,
    0x080b0c090f0f0f0f0f0f0f0a09080c0d08170d0a170f0c0f0f0a092f17170f0f0c0a0f0f0c080b0c,
    0x0f1f170f0d0a0d0f0f0f0d0d17170c17170c0a080c0b17170a1f08270f0f170c0f0d0d1f170f0c0a,
    0x01171f17080c]) (n := 45)
  decide +kernel

/-- 38 leaves below this path. -/
theorem tile0202 : Checked
    (route [1, 6, 4, 12, 3, 9, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170f0f0c0f0b17080a1f090f170a170c17080c0b0d0b170f0c170f0c0a17170a17081f0b170c0b0c,
    0x010f170c171f0c0a170f270f0f080c0d0a17170c170827090f0f0a170c1708170f0c090c]) (n := 45)
  decide +kernel

/-- 30 leaves below this path. -/
theorem tile0229 : Checked
    (route [6, 5, 9, 0, 4, 11, 12, 8, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c170b0f0f080f0e170b0c170b0f0f080f17080c0f0f080f0b1f0f0b170e0c170d0d17170c0b090c,
    0x01170f170c0c0f0b2f171f0f0d0d0f0b0c090f17]) (n := 45)
  decide +kernel

/-- 14 leaves below this path. -/
theorem tile0246 : Checked
    (route [10, 4, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f270a0f0f0c17170c1f170c170f0c090a0b0c0b1f170f0c0c09]) (n := 45)
  decide +kernel

/-- 49 leaves below this path. -/
theorem tile0259 : Checked
    (route [10, 6, 12, 5, 13, 3, 12, 4, 7, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1f090f0f080f0c170f0c080c0b170f0f08170b0e0f0c0c0f0f0f0c08170c0f0d0f0a0f0d0f0a0a09,
    0x080f0a0d0f170a170c0c080b1717081f0b170c0c0f170f0c080f0d0f0a0f0d0f0a0a0f1f0c0f0f08,
    0x011f0f17081f090c0f0f0f0f0c080c0f0f0f]) (n := 45)
  decide +kernel

/-- 51 leaves below this path. -/
theorem tile0328 : Checked
    (route [5, 9, 4, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x091f0b0c0917170f0e0f0b170c0817170c170e170b170c09170d0c0e171708170d0a170d0f0d170d,
    0x081f1709170a2f082f17090b170c090e1f0d2717170c170e0f0f0c170e09170d0c1f0f0f0c0f0d1f,
    0x011f17090f0c171709170a0f0c1f1709170b1f0a0f0c]) (n := 45)
  decide +kernel

/-- 66 leaves below this path. -/
theorem tile0360 : Checked
    (route [3, 2, 8, 3, 4, 12, 0, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0b0d0c0e17170b0f0f0f08170c0d170c1f170b170c17170b170c080f0f08170c0e27170c0c0d0e0c,
    0x0f0c0a0f0f0c090f0f0c1f09081f1f0c1f170c170d0f0f08170c080d0f0f08170c0f0f08170c0809,
    0x0c0b170f0c081f1f17090f0f0c1f092f1f170f0d0a0c1f171f0a0c090d0b0d0f1717170c0b0d1f0f,
    0x01170f0c0f0f0c1f0f0d0a17]) (n := 45)
  decide +kernel

/-- 9 leaves below this path. -/
theorem tile0374 : Checked
    (route [10, 11, 12, 4, 3, 8, 7, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01171f17080c2f170f0d17091f170d080c0a]) (n := 45)
  decide +kernel

/-- 66 leaves below this path. -/
theorem tile0411 : Checked
    (route [4, 12, 11, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0917170a171f0a09170f0f0d0a1717081f0f0d0a0c1f171f17090b0f0f0f09080f0d0a0b090c0e0d,
    0x091717170f0d0b0f0d0d0c27172717090b0c080f0f0f0d0d271f17170f09170a0d0b0c08170d0a0b,
    0x0d0d17270c1f1709271f0817170f0d0a090b0c080b0f170f170f0d0d0c080f0d0a1f170f0d0a1717,
    0x010f170d171f0c0f0f170d0f]) (n := 45)
  decide +kernel

/-- 5 leaves below this path. -/
theorem tile0467 : Checked
    (route [5, 11, 10, 1, 11, 6, 0, 2, 3, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0117270c0f170a1f0c0a]) (n := 45)
  decide +kernel

/-- 80 leaves below this path. -/
theorem tile0472 : Checked
    (route [13, 0, 2, 3, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0a1f0d0d2f0b09370c1f1f0f170a17090e170c0d1f0f080a170f0c170a1f0b090f170d0c0d170c,
    0x0c0d170f0f0c170b0a090d17170f090f170a0c0d1f0f0c0b08170f0f0c0f0d0a1709170b270f0a0f,
    0x09170f0a0c1f0f0c0b090d0f170c0f090f0b0f0f0a0a170d0f0a0f0d0d0f270a0f0c0b080f0f1717,
    0x01170f0f0c0f170c0f0b09170f0c0f0d0a0d1f170a0f0d0f0a0d171f0f0f0c0f0b0f0f0c0a0d0f17]) (n := 45)
  decide +kernel

/-- 14 leaves below this path. -/
theorem tile0479 : Checked
    (route [1, 11, 0, 9, 3, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0117270f0b17270c0d0a172f0a17270f09170c0a2f0d0e0c0f170c0b]) (n := 45)
  decide +kernel

/-- 53 leaves below this path. -/
theorem tile0585 : Checked
    (route [5, 7, 1, 11, 9, 13, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f081708170a170c0d0f0f0b1717170c0b0f0f170a0b080d090f170f08090c0a0e0f1f0f080d0c,
    0x170f09080e0b0f170f0c0a0f0f0c09170b0b0d1f170c0f1f0f090a0b09170f270b170f09090d0c0f,
    0x011f1f090f1f0d0c0f170d0f0c0a170f0b170c0f1f0f0f09170c]) (n := 45)
  decide +kernel

/-- 59 leaves below this path. -/
theorem tile0645 : Checked
    (route [2, 5, 13, 7, 4, 6, 8, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170f0f080e1f170f0f090e0b090a0f0f0a17090f170c0b0f0f0e170c0a080b091f1f0f0f080b090a,
    0x0f0f0a0f0c0b090f17090a081f0f0c1f09170f090a0f1f0e1f0c0f1f0c0b170f0c0f0f0c0f0b0b09,
    0x010f1f1f080e1f0c170f1f0e0f0c0b0f170f0a0e270c0b09170f0f080f0b090a0f170e0f0c1f]) (n := 45)
  decide +kernel

/-- 43 leaves below this path. -/
theorem tile0754 : Checked
    (route [4, 11, 0, 13, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c170f0b1f09170c080d0e170f090f0f0a0f091f0b0b091f17080f0a17170f09170b170c0b090a0d,
    0x170a170d171f0a170c1f0d091717170d0e170c0f0b0b171709170f090f0c0f0f0917090f17090a1f,
    0x011f1709170c]) (n := 45)
  decide +kernel

/-- 40 leaves below this path. -/
theorem tile0933 : Checked
    (route [11, 8, 7, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x17090a0f0f0f090f17090c0d0f0f091f0f090f0f090a0d17170a0f170a27091f0a0d0c080a090c08,
    0x010f0f0f170f0b09090f0f1f0c09170a0f0f0d0f17170908170f090f1f090a0c170f0c0a0d08172f]) (n := 45)
  decide +kernel

/-- 63 leaves below this path. -/
theorem tile1115 : Checked
    (route [8, 2, 0, 8, 9, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170c170f0f0c0b170c0927170c0917170c1f0d170c27170d170c090a2f1f091f09170c080e0d0c0e,
    0x090f170c0f0f0c17270c0b0a090d0c27171f0f0917080c0e170c1f17091709170c1f0d1f0f170c0b,
    0x080d170f0c0c1f270f1f0c0f0f0c372f0c0d2f17170c2f080d0b0b0f170c0f0f0c1f171f0d0c0b0a,
    0x011f1f170927]) (n := 45)
  decide +kernel

/-- 29 leaves below this path. -/
theorem tile1253 : Checked
    (route [1, 9, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170c170f0f0c0c0b080f0f0c170f0c08170f0f0c0c0b09170f0f0c0c0f0f0c091f170f0c0c08090a,
    0x010f17080f0f08090f0f0c1f0f0f0c0c0a27]) (n := 45)
  decide +kernel

/-- 31 leaves below this path. -/
theorem tile1283 : Checked
    (route [9, 8, 7, 1, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x170f0f0c0c0e0c0e17170f170f0f0c0c0e0c0e080a0f0f0f090817170f170f170c0c0e0c0e0a0908,
    0x010f0f080f0f08090f1f0f17090908090f170917170f]) (n := 45)
  decide +kernel

/-- 43 leaves below this path. -/
theorem tile1299 : Checked
    (route [1, 0, 11, 6, 8, 9, 0, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x1f080f0f0f080a091f17090b1717091f1709080c0e0d0d0f0f0d1f0d1f171f17090d1f0c0e0d0c0a,
    0x0c0e172717090a17090b0f170d170d2f0d0c172f0d170f170c0e270c171717080a27091717090c1f,
    0x01271f1f1709]) (n := 45)
  decide +kernel

/-- 2 leaves below this path. -/
theorem tile1320 : Checked
    (route [9, 0, 8, 9, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x010f0f08]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
