import SPR.N8.Atlas566.Check39

/-!
# Kernel checks for 1001 leaves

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
theorem tile0048 : Checked
    (route [5, 11, 6, 3, 1, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f0f0c]) (n := 45)
  decide +kernel

/-- 69 leaves below this path. -/
theorem tile0068 : Checked
    (route [11, 6, 0, 3, 1, 4, 12, 11, 10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c090f0f0f0f080f0f0f0c09170f090c170a0d080d0f17170c08170f0e0c170a170d0f0d0f0a0d0b,
    0x0d0f0f080f0a0f0f08170a090f0d0f0a0d0f0f0f0f0f0b0f0a0d0d0817170b170a170d0f0d0f0a0d,
    0x0a0d0f0f0f0f170f0c080f0a0d080d0f0f0f0c080f0d0f0a0f0d0f0a0d0c0f0f0f0f0f09170a0d08,
    0x010f0f0f170d0d080f0f0c0f0d0f0a0f0d0f]) (n := 45)
  decide +kernel

/-- 80 leaves below this path. -/
theorem tile0071 : Checked
    (route [10, 1, 4, 12, 11, 10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c170f0c09270c0b0f0f170c0f0d0f0a0d0f0d0a0b17170f0c170c0f0f080f0c0f0d0a0b090e0c08,
    0x0e0f0f0a0f0f0a0f0f0a170f0d0a170c0b170f0f0d0a090e17170f0c0a1f170c0f0f0c090f0f0817,
    0x1f170917171f0f0a0d17170c090b0c0f0f0f0f0d0d080f0d0a170f0f0d0c0f0f0f0c080f0d0a090b,
    0x010f0f0f0f170c090c0f0a0d0f0f090d170f0f0d0a170f0d170917090f170f09080f0d0a0e170f09]) (n := 45)
  decide +kernel

/-- 16 leaves below this path. -/
theorem tile0100 : Checked
    (route [4, 13, 8, 10, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f1709170b0f0c170f090f0b0f0d0f0c0f0d0f0a0f0d0d0f0f090f0b080f0c]) (n := 45)
  decide +kernel

/-- 77 leaves below this path. -/
theorem tile0174 : Checked
    (route [8, 7, 13, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f080f0d0a170c0f0d0a0b090d17170f17170a0d17090e0a170c170b0b1f0c17170d0f0a0f0c0d,
    0x0e0c1f0f0b0f0a0d0f0d0a170f0b0f1f0f0b0a0c0f0f0d17170f0d0a081f170b0f0c0c0f0d0a1f17,
    0x0d0f090b0e0f0f0a0f170f0d0a17170d0b1f0c0e0c171f0f0b170d0a0b0f0f0f0c08170f170f0b08,
    0x010f170f1709080f0f0f0a080f0f0f0808170b090c0d170f0b1f0f0f0d0f090c170f]) (n := 45)
  decide +kernel

/-- 74 leaves below this path. -/
theorem tile0237 : Checked
    (route [8, 12, 11, 4, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170c0a0f170b0f0c17170b0f0c0a09170c0b1f170a17170a1f0e1f170a090d170c170b0f0c0b0e08,
    0x0b0e0f0f170a17170a0f0c0b0e170b0f0c0f0f0a0f090f0c1f1717080b170c1f170f080f0d0f0d0d,
    0x0f0c09170c17170c1f0b0f17080f0d0a1f0c1f170b1f0f0d0a170c09170c0b1f170e170b170c0f0c,
    0x011f0f1f0a170c17170a170c0b0e170b170c0f0f08171f0a170c0b1f]) (n := 45)
  decide +kernel

/-- 43 leaves below this path. -/
theorem tile0261 : Checked
    (route [12, 13, 3, 12, 4, 7, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c0c170f0f080c0f0f170c081f0c090a090f0f0f1f0c09081f0c0f0f0f170c0908170c0a0b0e0d,
    0x0c0f0f0f0a08170c090f0f170f0f0c090d08170c0b0f0f0a0f0f1f0f0c0c0d080f0f1709080f0f08,
    0x010f0f170917]) (n := 45)
  decide +kernel

/-- 27 leaves below this path. -/
theorem tile0293 : Checked
    (route [1, 11, 12, 10, 4, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f0a0f0c090f1f170a0e170b170c17170f0b0f0c170f0b0f0c0a0e081f17080f0c270b09170c0b,
    0x01170f0f0a0f0c0f0f09080f0c0b]) (n := 45)
  decide +kernel

/-- 4 leaves below this path. -/
theorem tile0337 : Checked
    (route [12, 4, 12, 2, 11, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f170f17090808]) (n := 45)
  decide +kernel

/-- 46 leaves below this path. -/
theorem tile0359 : Checked
    (route [1, 3, 4, 12, 0, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d1f0f0f0c17090f0f08170c0f0f0a081f0f0c090b0d0c0e171717170a170f080b0d0e170c0c0a0b,
    0x2f1717170c0b0f0f0c080c0f0f0f091f0f0c0b0d170c0c17170c170f080c171f170f0f080c2f090b,
    0x010f1f0c0f0f0c170f0c0a0c]) (n := 45)
  decide +kernel

/-- 43 leaves below this path. -/
theorem tile0362 : Checked
    (route [9, 8, 3, 4, 12, 0, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f17170c0d170c0f0f0c0f0f08080f0f08170c0b170f0c0f0f080f0c0b09170f08170c0c0d0e0c0b,
    0x0f0c0c0c1f1f0c0f171f17090b0d1f1717091f0817170c170f0c090f0f0c1f09080b0d0c0e17170b,
    0x010f0f0c2f17]) (n := 45)
  decide +kernel

/-- 34 leaves below this path. -/
theorem tile0449 : Checked
    (route [9, 10, 11, 6, 8, 9, 3, 8, 10, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c170f0f0c170b0a091f170f0c0c17170c0b0f0f0c170b09081f1709170b170a170d170f0c0d0d0c,
    0x010f17170f0d1f0b17090a0c1717170b0f09170b0a0f170a170b170c]) (n := 45)
  decide +kernel

/-- 57 leaves below this path. -/
theorem tile0451 : Checked
    (route [2, 10, 8, 10, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0b080f0c0c0e0a0f170c17170c0c170d0f170b0f0c0c0f17170c08170d0f0d0f0f0b0f0c0c0a09,
    0x170f0c09080b0c170f0c0d0f170b0f0c0f0d0f0c0c0e0f1f0f0c08170f170d0f0d0f0d080f0a0f0f,
    0x010f0f0c0f0c0f0d17170f17080c171f0c090b1f0f0f0d0f0f0c170d09270f0f0a0c]) (n := 45)
  decide +kernel

/-- 69 leaves below this path. -/
theorem tile0680 : Checked
    (route [3, 11, 6, 8, 0, 9, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0a0f0f0f0f0a0d0817170a0d2717080d171f170d0a270d09172f0a0f170a091f170a17090d0c0e0c,
    0x0d170b090c0e2717170c17090d0f170c0b0f0f091f0d17170f0d17090e081f0c1f0f0a170827090d,
    0x0c0f0b0f1709170f0d0d17170c0d0a081f0f1f08171f0a0d0f1f0c0d0a091f270f170d1f0d0a1f17,
    0x010f1f0c0f0b1f170d1f0f0f0a0c0d0a0f17]) (n := 45)
  decide +kernel

/-- 65 leaves below this path. -/
theorem tile0738 : Checked
    (route [3, 2, 0, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c0d0f0f0e1f0f0c0f0f0c0e090f170e1f0f0c0f0f0a0e0908170f170e09170f0f0c0e080c0d0a,
    0x170a080c090d171f1f080d170f170d0a170b09171f1f080d0f170d171708170e170b0d090c0e0f17,
    0x171f0f0f080c0d170b171f1f0c0d0f0b081f17080c0f170c170f170c0a0d170b0f0f170a0f0b0d0f,
    0x010f0f0d0f0f09170c0d]) (n := 45)
  decide +kernel

/-- 9 leaves below this path. -/
theorem tile0825 : Checked
    (route [13, 4, 9, 0, 6, 8, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x01171717170f0f091f080d0e09170c0d0f0c]) (n := 45)
  decide +kernel

/-- 31 leaves below this path. -/
theorem tile0876 : Checked
    (route [8, 2, 4, 7, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0f091717090c0f0d170d0c1f0f0c0a0f0f0c170d170f0c0d170e17170c0f0d0f0d0c170f0c0a080d,
    0x010f0f0c1f17170a0c0c1f1f0c170d17170c0d170e0f]) (n := 45)
  decide +kernel

/-- 60 leaves below this path. -/
theorem tile0893 : Checked
    (route [3, 7, 1, 2, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0f170f170c08170f0c0d0d0f0f0c1717090d0f170d0c0d1717170c090f0f0f0d0d1f0d1f0e0c0e0a,
    0x0a170d0d0d170f0d1f0f0c17170a090d0d27170f0d170d08271f1709081f0f090b091717090e0e0c,
    0x010f17271f090d0d1f170d171f0d0c1f1f0d0f0b170d090d17170c170e27090e0f1717090f170917]) (n := 45)
  decide +kernel

/-- 18 leaves below this path. -/
theorem tile0896 : Checked
    (route [3, 4, 1, 3, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x011717080f0917170d170e0f0b0f170f0d0a0f0b17090f0b080a0f17170d0a17090f0b09]) (n := 45)
  decide +kernel

/-- 30 leaves below this path. -/
theorem tile1054 : Checked
    (route [4, 8, 6, 11, 10, 5, 7, 13, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0c1f170c0b08170f0b170c170c170d170f0b1f09170c08171708170c0b17270f0c080f0d0a170d0d,
    0x0117170817170b091f0b1f0c1f170b170f0b0917]) (n := 45)
  decide +kernel

/-- 26 leaves below this path. -/
theorem tile1120 : Checked
    (route [10, 8, 8, 2, 7, 8, 9, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x080b0e0d0c0c270f0f0f0c0c0f170c0f0f170c0f0f0c080b0c1f0d0d0f1717080e0f0c0f0c0c0e0c,
    0x010f1717170f17170c17170d]) (n := 45)
  decide +kernel

/-- 53 leaves below this path. -/
theorem tile1165 : Checked
    (route [13, 4, 3, 10, 12, 0, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170c17170f0d170c0b0a0f0f1f08170c0d0f1f170b0e170c171717080e170c0a1f0d0d0b0e1f0c09,
    0x08170c0e0f1708170c170d0a172717170b080e170c171f08170c170d0a0b170d0d1f0c0e1f0f0c1f,
    0x010f170a270b0f0c0f1717170f0c0f1709170c0b080d0d17170f]) (n := 45)
  decide +kernel

/-- 51 leaves below this path. -/
theorem tile1188 : Checked
    (route [8, 11, 0, 10, 8, 6, 9, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0b0d0c0e0b0c0f0f0c170f08170a0d1f170d172f1f080d0f170b17080a1f0c0d0b0f170b1f0d0c0d,
    0x0b0e0f1f0c1717081717081717080f0f08090c0d0b0f170f0c170f0c0b0d1717081f0c171f08170c,
    0x01171f171f0c0c0b0f0f0f0c0c170f0f0c170f0c0f0c]) (n := 45)
  decide +kernel

/-- 17 leaves below this path. -/
theorem tile1290 : Checked
    (route [12, 7, 11, 1, 6, 2, 0, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x010f170d0f17091717090e170f170b090c0d0f0f170c0d170f1709170f0e0c0e0d0c]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
