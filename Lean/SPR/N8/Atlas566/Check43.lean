import SPR.N8.Atlas566.Check36

/-!
# Kernel checks for 968 leaves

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

/-- 4 leaves below this path. -/
theorem tile0037 : Checked
    (route [5, 11, 6, 3, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01171f090f0a170c]) (n := 45)
  decide +kernel

/-- 14 leaves below this path. -/
theorem tile0078 : Checked
    (route [8, 11, 12, 11, 10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0d0f0f0f0d0f0d0d0f170d0f170f0d080f0d0f0d0f0a0d0c08]) (n := 45)
  decide +kernel

/-- 44 leaves below this path. -/
theorem tile0182 : Checked
    (route [4, 12, 2, 11, 3, 1, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c1f0f09170c17170a170c0f0c0b0d0f0f0b0f0c080a1f0f080c1f0f0c170f0c170c0a170c090b0e,
    0x170c0f0f0a090e0f0c0b170f0c1f091f091f0f0c17090c1f0f0c0f0f090f0c0f0c0b170f0c081f0f,
    0x01170f0c0f0f170a]) (n := 45)
  decide +kernel

/-- 3 leaves below this path. -/
theorem tile0223 : Checked
    (route [12, 11, 12, 0, 11, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f1f090d]) (n := 45)
  decide +kernel

/-- 83 leaves below this path. -/
theorem tile0230 : Checked
    (route [13, 5, 9, 0, 4, 11, 12, 8, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f080c0f170f0c080a0f0d0d0f0f08170f08170b0f0d0d170c0b0e08091f1727090e170c170b0b,
    0x170c0c0f0d0f0a0d0f0f0f080f0a0f0d0d1f0c0b0e0f0f090f0c0f0b170f0f080a17170a0c171709,
    0x0c170a0f0d0d0e08170f0f080f0d0f0a0d170c0f170f0a0d0f0c0b0f0f1f0c080f0f0f09080f0f08,
    0x0f0f0f0c08170d0f0d0f0a0d0f0f090f0b0f0c0f0f0f0f09080d170f080f0b0c1717090f0f080f0b,
    0x010f0f0f0c0d]) (n := 45)
  decide +kernel

/-- 50 leaves below this path. -/
theorem tile0258 : Checked
    (route [3, 6, 12, 5, 13, 3, 12, 4, 7, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170c17170c170c08170f0c170f0c08170c0b09091f0c0f1f0f170c0908170c170a170d0f0d0f0a0a,
    0x0c0f1f170c0f0a0d170c0b080f0f170c0d0f0f08170c170c080f0f0c170f0c08170c0b0f0f0f0c08,
    0x010f0f170d0f0a0d0f0f0f08170c0f0a0d17170c]) (n := 45)
  decide +kernel

/-- 73 leaves below this path. -/
theorem tile0358 : Checked
    (route [5, 0, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x17170b0f0c0d0f1f170f0a0c0b170f170b170a0f0c0b0c170a0f0d0f0d0f0d0c1f170d0f0c0a0b09,
    0x170a0f0d0f0d0f0d0c0b171f0f0f0c0d0b170c0a171f0c170d0f0f0c0a17170c171f0c0f0d0c170d,
    0x0b0f080d0f0c0d170f0f0c0f0a17170f0a0c080b0f0f0f0b080f0f09170f0c0f0c0b0f0a080c170d,
    0x011f0f0f0c0c0f0f0c0d171f0c17170c170a0f0d0c170d170f0f]) (n := 45)
  decide +kernel

/-- 76 leaves below this path. -/
theorem tile0384 : Checked
    (route [1, 3, 6, 5, 13, 12, 4, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f090f0c17170c0f0c0f0f080f0c17170c0f0c0a170f0f080a170c090d0e0b081f0f080f0c0c0a,
    0x0c0f0f0c080a17170c0f0f0c0f0f0c080a0917170f08170c1f170c090e0c0b1f0f0f0a0c170f0c09,
    0x0f0c090e0b0817170b0f080f0c0c17170a1f091f0f0f08170c1f170c090e0c0f0f0c0f0f0c08170f,
    0x011f1f17081f090b0f0f0c1f09171f170c170f0c090e0b0c0f170c1717170c17]) (n := 45)
  decide +kernel

/-- 63 leaves below this path. -/
theorem tile0448 : Checked
    (route [7, 2, 10, 11, 6, 8, 9, 3, 8, 10, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0a0f0f0c170b170f0f09170f0a0f0d0d0e170c0a0b0f0f0a0f0b0c090c0f170a170f0a0c1f0c0d,
    0x0d170a0d170c0b170c0f170d17170c0f0f080f0b1f0c0b170a170d0d1f170b0f0c0c0e0f0f0c1f1f,
    0x170d0c0f170c0f0d0a0d1f0f0f0b170f170b0f0d0f0a0d0a0c091717170f0c0f0a0d0e0f0f1f080f,
    0x0117170f1f08]) (n := 45)
  decide +kernel

/-- 44 leaves below this path. -/
theorem tile0535 : Checked
    (route [1, 4, 3, 9, 11, 6, 7, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0b0a170f0b0d081f170c0a1f170c0d0d0f0f09170b0f0f0b0c170f0b170c08170f0917081f0c0a0d,
    0x0f090f0d0a0d08471f0f0f1709170c0d270b080e0c0d1f0f0d0f0f0a0f0b0c170f0d270c170b1f0f,
    0x010f170f1f170b0f]) (n := 45)
  decide +kernel

/-- 65 leaves below this path. -/
theorem tile0560 : Checked
    (route [6, 3, 8, 0, 10, 12, 4, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0f0f0f17170f170c1f0a080d080d270c0d0f0f0a170b170c17170c0e1f0c1f0d170a0f0d0d0b0c,
    0x0f0f0f0f0f0f090c080d0d080f1717080d3f0a0c0d0f0f080f17081f0c0b2f170c0c170d170a0f0d,
    0x0c080d0d170f17080f0d0c0f0f1709080f1f270c081f170f0f080c08090c1f0d0b270a0f0d0d0f0f,
    0x010f0f0f0f0f0f0f0a09]) (n := 45)
  decide +kernel

/-- 10 leaves below this path. -/
theorem tile0577 : Checked
    (route [7, 10, 12, 4, 8, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f17090f0f1f0f0d0c090d0d17170c170d0d]) (n := 45)
  decide +kernel

/-- 14 leaves below this path. -/
theorem tile0731 : Checked
    (route [3, 3, 1, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x011f170f09271f17090c0d2f0f170c1f09170b0d08173f17090c0e0a]) (n := 45)
  decide +kernel

/-- 36 leaves below this path. -/
theorem tile0733 : Checked
    (route [3, 13, 10, 3, 1, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c0d0a171f0f170a0c0a0d090f0f170c0a17170d0f1f0a0f170a0c0d0a1f17170d17170c0d0a0908,
    0x01170f1f170c0a0d0f270c170f1f0a0c0f0f09170c0f170a080c0a0d0f0f0f0f]) (n := 45)
  decide +kernel

/-- 26 leaves below this path. -/
theorem tile0762 : Checked
    (route [4, 11, 9, 8, 7, 13, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x27090e170c0d0f0c1717081717080f0a08170c1f1708170a170c0f0f0a1f08170c1f0b0b090d0e0d,
    0x01170f0d170d170f0c17171f]) (n := 45)
  decide +kernel

/-- 57 leaves below this path. -/
theorem tile0819 : Checked
    (route [2, 7, 13, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c0e0917170f17080e170c0f170f09170a0b0f1f0a0f0b170c170f080a0b090d0c0e0f0f0f08090c,
    0x170f090d0f171f0a0d0c0f170a1717170d0c1f0b0d17170f0f0f0b0a0b1717090a0f17170a0a0b0d,
    0x0117170c0f17090c17170c1f0f0c0f170f0d0c170f0c0f0f080f0c081f0a0c0d0e0f]) (n := 45)
  decide +kernel

/-- 38 leaves below this path. -/
theorem tile0948 : Checked
    (route [8, 7, 9, 4, 8, 0, 8, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0f0f090a170f090f0a0d0d1f1f0c1f270a171f0d0c091717170d090a0d0c1717170d0d17170c0d0a,
    0x01170f0a170f0a0c170f0a17170a0c080f1f17270d0c0d270f17080f17080c0d0a091717]) (n := 45)
  decide +kernel

/-- 32 leaves below this path. -/
theorem tile0954 : Checked
    (route [1, 9, 4, 10, 1, 7, 8, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0c0a0b17170b1f0b17170b1f170d0c1f170b090a0e0d0f1f0a1f0f170d17090a0c0f170a0d0d0a0b,
    0x011f2717170a170d0a0d0f1f0d170b170f170c080f170f17]) (n := 45)
  decide +kernel

/-- 27 leaves below this path. -/
theorem tile1021 : Checked
    (route [1, 9, 6, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0d1f0c1f170d0b0b1f17170c0b090d0c271f0917170f0c170f0c0b0b170f0c09170d0d1f0f0b0c0c,
    0x010f2f0b17091f1709170f0c0f17]) (n := 45)
  decide +kernel

/-- 72 leaves below this path. -/
theorem tile1064 : Checked
    (route [7, 6, 4, 3, 10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170a170c0c0f17170a1f0c0d17170c17170c0b17170e0c17170c170e1f170c091f0c0a0d1f0c0b09,
    0x1f170c17170c170a0f0d0d1f0c1f170c0e0a0d270c0b0f170c170f0f080a0f0f080f0f080a0c0d17,
    0x090b171f080c0a0d1f170a170c0c0f0f0f08170c2f170c0a0d27170c170e0f0f08270b091f170e0c,
    0x010f0f0f080f0f080c0d170f081717080c170f0f0c0f0f08]) (n := 45)
  decide +kernel

/-- 15 leaves below this path. -/
theorem tile1141 : Checked
    (route [4, 5, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x01170f09270b171f0b0f1f0b090d17170f0a17090e0f170b0f0f0a090d08]) (n := 45)
  decide +kernel

/-- 55 leaves below this path. -/
theorem tile1145 : Checked
    (route [11, 6, 10, 3, 12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0b170d0d0a0c2f17091f17090f1727080d1f1f170d0f0f080b1f0f0b090c2717090b170d0d0a0c09,
    0x1f170d1f090f1709170d17170b170d0f0f080f0d09080c1717170c0f0b08170d170f080f0b170d09,
    0x01171f3f170d0d0a1717170d0d1f090f0f0f0f0f170c081f0f090b0d080d]) (n := 45)
  decide +kernel

/-- 44 leaves below this path. -/
theorem tile1227 : Checked
    (route [0, 13, 8, 2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f091f080e172717090e170b0b090a2f0f0f0d0a1f1f1f0b1f090f0f0817080f1f0b090a0e0d0c0d,
    0x0f170b17090c0b1f1709171f0c2709270d0a0b0d171f1f0b0e2f0b3709271727172f0d0c0e0d0f17,
    0x01171709171f0f09]) (n := 45)
  decide +kernel

/-- 23 leaves below this path. -/
theorem tile1266 : Checked
    (route [4, 6, 0, 2, 8, 0, 1, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0f0c1f0f170b17090d0f0f0c0c17170f090d0f0f0c0c09172717090d170b17170f0f0c0c0e0c0b0e,
    0x011717170b0d]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
