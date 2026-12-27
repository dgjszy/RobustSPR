import SPR.N8.Atlas566.Check25

/-!
# Kernel checks for 972 leaves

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

/-- 1 leaves below this path. -/
theorem tile0005 : Checked
    (route [4, 3, 9, 6, 8, 0, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0117]) (n := 45)
  decide +kernel

/-- 20 leaves below this path. -/
theorem tile0018 : Checked
    (route [0, 11, 1, 11, 8, 10, 9, 6, 8, 0, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01171f0a0f17090f0d0f0a0f0d0d0f0f090f0f0c0a171f0a090f170c0f0f0c090f0d0f0a0f0d0d0c]) (n := 45)
  decide +kernel

/-- 9 leaves below this path. -/
theorem tile0020 : Checked
    (route [0, 8, 11, 8, 10, 9, 6, 8, 0, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f170f0d0f08170a0c0f0f0d0f0c0c0f08]) (n := 45)
  decide +kernel

/-- 31 leaves below this path. -/
theorem tile0061 : Checked
    (route [11, 11, 12, 11, 3, 6, 8, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0808170d0f0a0d0b17170f0d170a0d0f0f1f0d080f271f0f1709171709080b0c08170d170a0d0b09,
    0x011727170d0f0a0d0f170d0f171f170f0f0c1f090b0c]) (n := 45)
  decide +kernel

/-- 68 leaves below this path. -/
theorem tile0085 : Checked
    (route [6, 8, 3, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0b1f0f0c0c1f0f0f0909170b17170c0f0e0f0b0c0f0b170f0c0f0c0f0b0c170d0f0d0d0c092f0c,
    0x0f08080c0f0f0f0f090c0c170f0f090c0f0f091717090f0b0c170d0c170d0d0f0f090f0b17170c0c,
    0x0b0c0c170d0d17170c0f0b170f0c0c17170c170f0c0c170a0f0d0f0d0d170f0f090f0d0d170c0f0b,
    0x010f170c0f0f0c0f0f0c0f0f08170d0f]) (n := 45)
  decide +kernel

/-- 30 leaves below this path. -/
theorem tile0119 : Checked
    (route [13, 4, 8, 12, 12, 2, 5, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x17170a0b170f0c0f081f170b0b170c270b091717090f0c0f0d0f0a0f0a0d170c0f0f090f0b0f0c08,
    0x011f0f0b0f0f08170c1708170c17170c0f0c0b0e]) (n := 45)
  decide +kernel

/-- 89 leaves below this path. -/
theorem tile0143 : Checked
    (route [11, 12, 10, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0b0c0f0f09170f0c0a080b0f0f0c0f0f0f080c0a0f170a09170f0c0f0f090f0c0a0f170a090c090c,
    0x171f0a0f0c17080e0f0f0c17170c0a17170a0f080c0e0f0f0a0f0c0f0f0c17170c0a0f0f0a0c0e09,
    0x1f0f0f0b0c0a0d0c0e17170f0c0a1f1f0f170f0f0c0b0d0a0c0e090b0f0f0c17170c0a170f0c090f,
    0x17170c170f0f0a0f0f09090b0c090f170c0f170a17090f0f0c0f0f0c170f0c0a0a170f09170f170c,
    0x010f0f0f0917170f0f0a0c0f170a090b0c0b]) (n := 45)
  decide +kernel

/-- 14 leaves below this path. -/
theorem tile0167 : Checked
    (route [12, 0, 8, 4, 12, 10, 11, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f1f0d171f0f0b0f17090f17080c0a0d170f0f08170c0d0b080d]) (n := 45)
  decide +kernel

/-- 42 leaves below this path. -/
theorem tile0172 : Checked
    (route [0, 13, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0f0a0d17170d1709170c0f0b0b1f0c170f0f0b0f0f090c0a0f0f090f0b0f0a0f0d0d1f0b170c09,
    0x170c0a0d1f1f0f0b0c17170a170c0f170f0d0a0f0c0b170f0c170f0c0b090a0d1f0f090f0d170a0f,
    0x010f1f1f]) (n := 45)
  decide +kernel

/-- 10 leaves below this path. -/
theorem tile0290 : Checked
    (route [3, 4, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x012757170c0f0c270f0c1f0d170b0f0f080c0d0e]) (n := 45)
  decide +kernel

/-- 6 leaves below this path. -/
theorem tile0323 : Checked
    (route [3, 13, 12, 2, 4, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f1717080f0b0f0c0e0f0c]) (n := 45)
  decide +kernel

/-- 55 leaves below this path. -/
theorem tile0557 : Checked
    (route [6, 9, 3, 1, 0, 10, 12, 4, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f1709080d0f0d0d0f0f17170f0c080d170c0d2f170c17170c0e0f0f0a0f0a0d1f0c0f0d0d0b0c,
    0x170c0b1f0d170f0f080c0f0f081f0c0b090c0b0f0d0d0f0f0f0c0f0f080c0d1717170c0b1f0f0c0c,
    0x010f0f170f0f0f0f0b090d0c080d0f1717080c1f0f17080f0d0b0f170c17]) (n := 45)
  decide +kernel

/-- 53 leaves below this path. -/
theorem tile0627 : Checked
    (route [13, 4, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f0a0a1f170f09170f090b0d170c170f090f0a0a0b09170f091f0b270a170f0a170f0a0b09080d,
    0x0f0c09170f0817170b09170c0b0f17091f0f0f170b0f080b090d0f0c170a0a170f0f0a0f090d0f0c,
    0x01170f0f090a170c0f270a09171f170b1f0f090a0d170c17170b]) (n := 45)
  decide +kernel

/-- 41 leaves below this path. -/
theorem tile0714 : Checked
    (route [8, 2, 4, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c0c0e0c17170f0a09170b170f0c0d1f170f0c09171f09080f17090c0d171f0f0f0c0c0e0c080e,
    0x170f080d0f0f09170d08170c172709170c1f1f081f170c1f0a170f0c170a0809172f090c0d171f0f,
    0x010f]) (n := 45)
  decide +kernel

/-- 42 leaves below this path. -/
theorem tile0743 : Checked
    (route [12, 5, 13, 4, 9, 0, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0d170f170b0d0c092f0f1f0f09170c0a0f1717080a170f090c0e0d0f1717170c0d0a091f0f090b0b,
    0x1f170f0a0e17170a090f0f0b170a170f0a09080d171f1f1709170f09080e0d0c1f17170d1f1f0d0e,
    0x011f1709]) (n := 45)
  decide +kernel

/-- 33 leaves below this path. -/
theorem tile0925 : Checked
    (route [6, 9, 1, 4, 0, 4, 8, 7, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0d270b1f270b090f17170f0f090a0d0d0f17170d170e0b17270d170e0b170f0f0b0a1f0d090d0c08,
    0x0117170a170f0d0917170f090d270b1f0f0d1f17090b090c1f0f]) (n := 45)
  decide +kernel

/-- 72 leaves below this path. -/
theorem tile0949 : Checked
    (route [11, 8, 0, 8, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0a0c0a0f0a0c0f0f0f17170a0d0a0f0f0d0a0c09170f0f09091f170f0d090c0f0f0c0a170b0b0908,
    0x0f0f0c0f0f0f090d0f0f0d170d0c090f0a0a0f0f0f0f09090f0f091f0f0a0c090f0a0c0f171f170f,
    0x0a0c0f170f090a0f0f1717090d0c0f170f0a0d170f0d170a0c0f270d0f170d0f0f0c0d0a090c0a09,
    0x010f17171f09171709170f0f0b090a0c0d0f0f0c1f0c170a]) (n := 45)
  decide +kernel

/-- 25 leaves below this path. -/
theorem tile1034 : Checked
    (route [3, 3, 1, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x1717170c170b0c0e170f080f0b1717170c0c170b0e09170f080f0b17090f0b09270c1f0f09170c0b,
    0x010f17170c0f0b17080a]) (n := 45)
  decide +kernel

/-- 49 leaves below this path. -/
theorem tile1039 : Checked
    (route [7, 11, 8, 8, 10, 3, 1, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0d0c171f0f1f0f0b0a170b172f0c0e0d0a0f17170c0e0f1f0f0c0e1f170e1f0c1f170c0b0e0d0c0b,
    0x0c0e0d0f17170f080a170c0e1717170b0f0f0c1717080b0f0d0d0a0f0f081717080a27170e0b0c0e,
    0x011f17270b1f17271f080a0c0e0d0f171717]) (n := 45)
  decide +kernel

/-- 72 leaves below this path. -/
theorem tile1062 : Checked
    (route [5, 0, 6, 4, 3, 10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0c17170b0f0f0b081717080c170f081f0c1f0f0c170f0808170c0f0f0c170c0e0d0a270f0c0c0b09,
    0x0c170d1717170c0e170c080f0f0c170c0e0d0a171708170c0c0b0f170c170f0f0c1f080b0a0f0f08,
    0x080f0c0c1f1708170f081717080b0f0f08170f080b090d1f1f080c170f08170e170f080c17170c0f,
    0x0117170f0c0f0f0c080b0f0f081708170f0f080b0c0a1f0f]) (n := 45)
  decide +kernel

/-- 76 leaves below this path. -/
theorem tile1102 : Checked
    (route [10, 4, 7, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x17170c170d170d171717170f090e0b0d171f0b080f0f0b0c0d0f0f0d170f0917080f0c0d0a090d0b,
    0x0a1f0f0c0d1f17170f090b0f170b080d1717080f0e0e1f0f080c0f0f080f0e0f0f0908170c0a0d0e,
    0x0c0f170c080a0b17270a090c0d17170b170d17170f0f0b17080d0f0c170f090a0e0d17170c170d17,
    0x01171f1f0f0f0d0f0f081709170c0d0d0b0e170f0f090c171f0a1f09171f1717]) (n := 45)
  decide +kernel

/-- 51 leaves below this path. -/
theorem tile1108 : Checked
    (route [3, 7, 5, 4, 8, 9, 4, 11, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0c0d1f1f0c1f0e17170c090b0e091717091f2f1f080d271709170e090e170f090f090b270f09090b,
    0x2f2f0d171f0c170d1717082709170c27170c27090b0d271f1f0d0c0e0e0a1f1f0d1f1f0c2f170917,
    0x011f2f1f170c0d171f0c090e171717081f090e17090b]) (n := 45)
  decide +kernel

/-- 25 leaves below this path. -/
theorem tile1202 : Checked
    (route [8, 7, 11, 8, 6, 2, 7, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170f0c0e1f0c0f1f090f0f08170c0e0f17080c080d170f0f0808170c0a0d0f0f0d0f0d170f0c0d0c,
    0x010f170d1f0f0c0f1708]) (n := 45)
  decide +kernel

/-- 58 leaves below this path. -/
theorem tile1324 : Checked
    (route [13, 2, 6, 4, 1, 0, 2, 4, 0, 8, 11, 7, 8, 9]) := by
  apply checked (s := stream [
    0x170f17170c0a0d0f1f27080a1717170817090a171717081f090a080c0f172f0c1709170b0a0b0d09,
    0x170a08090d0a0f17080f0b17091f170c17170c0f170e170b09171f0b0f0b1f170b09080d0a080c0d,
    0x01171717170c0d0d1727170f090e0a1f170f092f17090e0a0817170817091f171f081f0f]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
