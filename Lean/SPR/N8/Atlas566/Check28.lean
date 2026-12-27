import SPR.N8.Atlas566.Check21

/-!
# Kernel checks for 950 leaves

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

/-- 48 leaves below this path. -/
theorem tile0011 : Checked
    (route [8, 8, 11, 3, 9, 6, 8, 0, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0f0b0a080f0b0c17170f0c0e170c0f170e0f0d0a170b170c0f0b0c17170f0c0f0a0c0f08170c08,
    0x0a0d0f0f0f0f080f0a0d0f0b0f0f08170a170b0f0b0c0d0f0d0f0f0c0f0f0c0f0a0f0d0f0d0d1f17,
    0x010f0f0f0a0c0f0f0f080c0f0d0f0d0f]) (n := 45)
  decide +kernel

/-- 29 leaves below this path. -/
theorem tile0035 : Checked
    (route [8, 2, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0d0f0d0f0d080f0f0f0f090f090f0c0f0a0f0d0f0b08080f0c0c0f0f0f0d0f0d0f0a08170c0b0e,
    0x010f0f0f0f0d0f0d0f0d0f0a080f0c080f0f]) (n := 45)
  decide +kernel

/-- 2 leaves below this path. -/
theorem tile0152 : Checked
    (route [3, 1, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01271f0c]) (n := 45)
  decide +kernel

/-- 54 leaves below this path. -/
theorem tile0198 : Checked
    (route [13, 3, 2, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170a090e0f0c0b0c17170c1f170f0d0a1f170f0d0a0c0b0f0f0a17090f0c0c08170f0d1f0d170a0d,
    0x170c0f0f0c090f0d0a0c0d0f170c170f0d0a170f0c1f170d0a0c090b171f0a0f0c1717170a0f0c17,
    0x0117170a171f0a0c0f170c171717090c170f0d0a1f1f0c170f0c090f]) (n := 45)
  decide +kernel

/-- 7 leaves below this path. -/
theorem tile0296 : Checked
    (route [5, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f170d1f0d27170d081f1f0d0a]) (n := 45)
  decide +kernel

/-- 65 leaves below this path. -/
theorem tile0316 : Checked
    (route [8, 0, 13, 5, 4, 12, 10, 11, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0b1f0f090f0b090a1f0f091717170c0a27170b170d0f0d0d170f270d0e1f09170f090b080a0c0e0b,
    0x0f0d0a2f171f17090f0d0a0f0d0d0c080e0a1717170f0d0f090a17081f0f090b0a1717170f0d0d27,
    0x1f170d170f0d1f090b1f081f170f170c17090a0c1f1709170f0d17091f1709170d0b0c0f0d0d1717,
    0x011717171f0c0e0a2f09]) (n := 45)
  decide +kernel

/-- 56 leaves below this path. -/
theorem tile0335 : Checked
    (route [1, 5, 4, 12, 2, 11, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x171f1f0c0a370817170f0c0e17090b0b2f1717091f1f0917171709170e0d0b0c0f0f0c1f090b0c0e,
    0x1f0f0f0c0b0a091717170c0a170f0c170b090b0d0c0e1f372f1f0f0f0c17081f0f080b0d0c0a0e08,
    0x011f170f0c1f0f0c0b0a171f2f1f090a0d0f0f170c08170f0f0c0a0f0f0c0817]) (n := 45)
  decide +kernel

/-- 4 leaves below this path. -/
theorem tile0480 : Checked
    (route [3, 8, 11, 0, 9, 3, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0117170c17270c0e]) (n := 45)
  decide +kernel

/-- 47 leaves below this path. -/
theorem tile0529 : Checked
    (route [2, 11, 13, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x090e170f0d09171f170d2f080e0b1f0c0c0b171f0d0f0c0f0f090f08170a170c270f0a090d170c0d,
    0x090f0f0c0f0f0c090c080d171f0c170f0f0c09171f0f0a0c081f0d0b170a170d0d17170f0d0f0f0a,
    0x01170f09170f090c0f0f17090f0f]) (n := 45)
  decide +kernel

/-- 46 leaves below this path. -/
theorem tile0587 : Checked
    (route [0, 8, 11, 9, 13, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0f0a0d170c0b570f0c0b0c0f170d171f1f170f0c1f1709170f080a0b0e091f0a170c0e0d0f0c0d,
    0x17090c27170d1f17170d170b0c090b17170c0a1f0d0d170f0c17090f0f0f09080f0f0f09170c0e0f,
    0x010f17170f1f090c0d0d1717]) (n := 45)
  decide +kernel

/-- 30 leaves below this path. -/
theorem tile0588 : Checked
    (route [7, 8, 11, 9, 13, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0f0d0f0c0d0f170d170f0c0f0c1f0f0c1f17170c27170c080e170c090d1f170c0f0c0a0e0f0c0d,
    0x010f0f1709170a0d0f17170c1f0c170a0d0c0f0f]) (n := 45)
  decide +kernel

/-- 72 leaves below this path. -/
theorem tile0615 : Checked
    (route [3, 1, 6, 4, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c0c0e171f17090d170c0f170a1709171f0f0c0b170f0c0a1f170c090d17170a17170c0c0c0e0a0a,
    0x0d0f0f0c0f090f0f0a170c171f0b1f091f17090c0b1f081f1f170c0b090d27170917170f0f0c0c0e,
    0x0c0e0d0c0e0c1f17270c0f170c090d172717170f0f0c0c0e0c0e0c0b170f1f170a0b270917081f0c,
    0x011f0f0f0b1f170c0e170817170c090d17270f17170f0f0c]) (n := 45)
  decide +kernel

/-- 11 leaves below this path. -/
theorem tile0622 : Checked
    (route [13, 8, 2, 7, 8, 6, 4, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0117170f170b09170a1f0c0f17090f0c080d0f0c1f0a]) (n := 45)
  decide +kernel

/-- 45 leaves below this path. -/
theorem tile0695 : Checked
    (route [2, 1, 10, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x1f090c0f170c0f0d0f0f0c170c090c0b170f0a0d0f0f0b0f0c0f0c0c0e170f17090f0f0c0c0e0a08,
    0x0f0f0c0c0e0f0f0d0f0d0f0d0f0f0c0c090e0f17170f0f0c0c0e0e0a170f0c0f0c17170c170f0f0c,
    0x010f1709170f0d1f170c]) (n := 45)
  decide +kernel

/-- 31 leaves below this path. -/
theorem tile0869 : Checked
    (route [2, 5, 4, 0, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x08080f0f091f1f0d17170d090b171f17090b0f0d0c1f1f0d170f0d0c081f1f0c0f0a170d170d0a09,
    0x011f170c1f0d170e270f0d0c0f0f0c0a17170c0f0f0c]) (n := 45)
  decide +kernel

/-- 24 leaves below this path. -/
theorem tile0881 : Checked
    (route [10, 11, 5, 9, 4, 7, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x170f090f0f081f1708170e0b0a0c17170f170f090c0a0c090b0f0f0f0f0f090c0a0b0f170b09090b,
    0x011f0f0f090f0f09]) (n := 45)
  decide +kernel

/-- 63 leaves below this path. -/
theorem tile1011 : Checked
    (route [8, 10, 8, 11, 3, 12, 5, 13, 4, 2, 6, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170b170c0f0f080f0c080c0a170c0b1717080f0d0f0a0f0a0d170f0c170d0f0c270f0c0f0d0b080e,
    0x0f080f0c080a0c17170a0f0c0f0c0c17270c2709270b1f17170d0f0f08090c1f170d170f0d090b27,
    0x170c1f0f0c0f0d0f0c0b171f170f0f080b27090c0a17170f0c17080a17170b170c170f0b170c091f,
    0x011f170c170d]) (n := 45)
  decide +kernel

/-- 51 leaves below this path. -/
theorem tile1031 : Checked
    (route [3, 5, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0d17170917080f0c0d0f0c171f0d1f0c17170d170c08271f091f0c170f09170c0809270f0c0c0e0a,
    0x0d081f0f0c0c1f1f08170d170d1f0d1f1f0c0b171f0c170d170d170d270b09170f0c0c0917170917,
    0x01271f0c170b27170c0d1f17091f0a170d170d170b1f]) (n := 45)
  decide +kernel

/-- 40 leaves below this path. -/
theorem tile1055 : Checked
    (route [11, 8, 6, 11, 10, 5, 7, 13, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0c0a091717170c1f0b0a27090b08472709170d170a271709270b271f09170d170a0f0d0a08170d0d,
    0x010f1709271709270b170f09170f0c170e17170b090c2f27170e0c0b0a0d171717170b0c0a17171f]) (n := 45)
  decide +kernel

/-- 45 leaves below this path. -/
theorem tile1087 : Checked
    (route [3, 0, 1, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0d170d170f0b0d0a17270a27170b170d170d0a090c0d2727270f0927170d170b0c0d0a17270c090b,
    0x090c37171f170b0a1f170d171f17081f0b0d0d0c0a172f1f0b0a0917170d2f1f0d0e1f17170b0c17,
    0x012f170917171f0c0a27]) (n := 45)
  decide +kernel

/-- 72 leaves below this path. -/
theorem tile1133 : Checked
    (route [8, 0, 8, 10, 2, 1, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0e0b0c171f0c170a1f0d1f1708170c0d0d0c17170f082f0b0e170c170f0d0d170c0f0f080c0c0b0e,
    0x0f0c171717080c0e0b171717080c170f0c0f0f0c08171f0c171f0c080f0f08170c0f0f08170c080c,
    0x0f0f0f0f0d0a0b170f0d170f0d0c0c170f0d170c0f0c0c17170b27270817270a171f0a080b0a1f0f,
    0x011717170c17170c170c170f170a0b0f0c0d0d0b0f0f0d0c]) (n := 45)
  decide +kernel

/-- 26 leaves below this path. -/
theorem tile1187 : Checked
    (route [1, 11, 0, 10, 8, 6, 9, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x17080c170f0c1f170c0b0c0e0b0c0f0f08170c1f170d2717170b0a170c0d0b170f0b0f0d170d0c0d,
    0x01171f0c0f0f0c170f0c1717]) (n := 45)
  decide +kernel

/-- 60 leaves below this path. -/
theorem tile1316 : Checked
    (route [8, 7, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0f0c0c0e0e0c080f0f0f0f0f0f0c0c0e0e0c0f0f0c0f0c0f170c0f170f0f0c0c0e0c0e080a090e08,
    0x0e0c0e0f0f0f0f0f0f0c0c0e0f0a08090a080f0f080f0f170f0f0c0c0e0e0c0f0f091f0c0f0f1f0f,
    0x010f0f0f17090f0a08090f0f0f08080f0c0f0f0f080f0a090f0a0f0f080f0c0f0f0c0f0f0f0f0c0c]) (n := 45)
  decide +kernel

/-- 22 leaves below this path. -/
theorem tile1317 : Checked
    (route [1, 9, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0f0f09091717090f0f0f0f0f0c0c0e0e0f0f170c0e09080f0f09171f090f0f0f0f0c0c0e080a0908,
    0x010f0f08]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
