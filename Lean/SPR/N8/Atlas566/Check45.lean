import SPR.N8.Atlas566.Check38

/-!
# Kernel checks for 999 leaves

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

/-- 22 leaves below this path. -/
theorem tile0053 : Checked
    (route [13, 3, 1, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x17170a0c1f170f0f080c0f0d0f0a0d0f0f0d1f0c170f0d0a09170f0c1f0f0d0a08170c0b0f0d0f0c,
    0x011f270a]) (n := 45)
  decide +kernel

/-- 47 leaves below this path. -/
theorem tile0059 : Checked
    (route [1, 4, 11, 12, 11, 3, 6, 8, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0f0f0a1f1f0c17170c090e0f170f0c17080e0c0b0f0d0d170f0f17170c0f0a0d0d080f0d0a080b,
    0x0c2709270f0d0a0817170f0d0f0d0f0a0f0a0d0f0f0f170f0f0c080d0d081f1f09170f0c0f0f0a09,
    0x010f0f0f0d0f0d0f0a0f0a0d171f]) (n := 45)
  decide +kernel

/-- 83 leaves below this path. -/
theorem tile0072 : Checked
    (route [6, 3, 0, 8, 4, 12, 11, 10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0d0f0f0f0f0a08170c0d1f0f0a0f0c0f0d0f0a0d0817170a0f0e270c0e092f170e170b170c0b0c,
    0x0f0f0c0f0d0f0f0f0f0c0f0c0f0a0d0d170f0c0f0c0f0a0f0d0f0a0d0817170a170f0c0c0e0f170c,
    0x0f0d0f0a0f0d0f0a0d0f0f0f0f170c0f0b0f0a0d080d0f0f0f0c0f0b080f0d0f0a0f0d0f0a0d090c,
    0x0d0f0a0f0d0f0a0d0f170d0f0f0b170b0f0d0f0a0f0d0f0a0d090f0f0f0f0a080d0f0f0f0c08170b,
    0x01170f0f0d0f]) (n := 45)
  decide +kernel

/-- 74 leaves below this path. -/
theorem tile0104 : Checked
    (route [5, 4, 8, 7, 11, 13, 8, 10, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x17170b0f0c0f0a17080f0f08170a0f08170c091f0f08170f0809170c0b0c0e1f0d0b0f0d0f0a0f0d,
    0x17170b0c0b090f170b0f170b170e0c17171f0c0b09170f0b170f0b0c0f0f081f0c170f0c0b090b0c,
    0x0f0c0f0c0f0a0f0f0a080f0f0f0b170a0e0f08170c090f0c0b0f170c170f0f080c0b0f0f090f0f0a,
    0x010f0f0f0f0a0c170d0f170c090b0f0f0c0f0a0f0c0f0f0a0f0c090f]) (n := 45)
  decide +kernel

/-- 73 leaves below this path. -/
theorem tile0192 : Checked
    (route [1, 4, 11, 12, 6, 3, 2, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1f0c0f170c090a1f171f0c0f0f0b090b0f170d0f1f0d171f0d0c0b1f0f0f0c1f0d0b090a0c0e0d0b,
    0x0d0a1f0f170c1f1f0f090c0b0e1f0f0d1f170917170c0f0f0c0f0d0a1f170f0a0c090b0e0a081f0f,
    0x170c0a0f0f0f0a0a090d0f0f0f0a0a0f0f0b09080b0c170f170927170f0f0c0f0f0a090b0c080d17,
    0x01171f0c0f170c090f1f0f170c0a08172f1f090b171709171717]) (n := 45)
  decide +kernel

/-- 9 leaves below this path. -/
theorem tile0250 : Checked
    (route [10, 13, 5, 3, 4, 11, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0117270c17270c170d0a1f0f170c17080a09]) (n := 45)
  decide +kernel

/-- 9 leaves below this path. -/
theorem tile0251 : Checked
    (route [12, 3, 4, 11, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0f1f170f170f0f080a0c08090d080d]) (n := 45)
  decide +kernel

/-- 3 leaves below this path. -/
theorem tile0257 : Checked
    (route [5, 5, 13, 3, 12, 4, 7, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01270f0d0f0a]) (n := 45)
  decide +kernel

/-- 89 leaves below this path. -/
theorem tile0431 : Checked
    (route [2, 3, 1, 10, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f0a170b090c370c0f0d0f0f0c0c0e0f0f0a0f0c0f0d0f0c0f1f0a0f0c0f0d0f0f0c0c0e090a0b,
    0x0c0e09170f170a0b170c0f0c0f0d0f0c170f0b0f0f0f0d080a0f170a091f170b0f0f0d0a17170a0b,
    0x0b0f0c170d0f0c0f0f1f0f0b0a0c0f170a0c0f0f0a170c0d0f0f0c0c0e17170a0f0c0f170c0f0f0c,
    0x17170f0a0f0f0a090b0f0f0a0f090f0c0c0f0d170c0a171f0c0f0c17170c0f0d0f0c0a090f0f0a17,
    0x010f1f0c0f170a0f0c0c1f0f0c0d0f0f0c0c]) (n := 45)
  decide +kernel

/-- 52 leaves below this path. -/
theorem tile0510 : Checked
    (route [3, 1, 12, 4, 3, 2, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c080d0d080f0f0c0f0f0f0b0f0f0b09081f170c0c1f0f0c0a08170d0f0a0f0d0d272708170c0c0e,
    0x0a1f0c080d0d170f0f09170b08170c170f0a0a0f0d0f0d0f0a0d0e081f0c0f0f0f171f0f0f170c09,
    0x010f0f0f0c0d1f0f0d0f0a0d1f170b1f0a170c0f0f170f0f]) (n := 45)
  decide +kernel

/-- 66 leaves below this path. -/
theorem tile0534 : Checked
    (route [8, 2, 11, 6, 7, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f170e0d0c0d0f0f0d17170e170c0d0a080f17170d0d170f0c0d171f0e170c0f0f0a0f0c080d0c0b,
    0x170f170c0d0e1f170e0a1717170e1f090d170a0c0d0f0f170d0d0f0f0e0f0f0d170c0f170c0e0d0f,
    0x0f0f0f0c0d170f0c0f0c0d080f0f0d170f0c0d0f0f0d0f0d0c0a0f0f0f0c0d170f0f0d170f090c0d,
    0x0117170f0c0d0f0f0d0f0d0c]) (n := 45)
  decide +kernel

/-- 64 leaves below this path. -/
theorem tile0633 : Checked
    (route [7, 13, 3, 1, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f090c0f0c0f1f0a0f0c0f1f0a170c0e0b09170f1f0e0b170c0f0f0f0f090e0b091f17090a0a0d0a,
    0x0a0d091f0f090c0f0f0a0f0c170f0f0c0a1f0c0b1f0f0f090c0f0c1f17170c0a1f0f0a0c0b0e170f,
    0x0b0c171f17090c0f0f170c0c0b0e1717171f170b0e0d0c090d0a171f0a0f170a1f0a0d1f0f0f0a17,
    0x011f170f0c170f17]) (n := 45)
  decide +kernel

/-- 43 leaves below this path. -/
theorem tile0734 : Checked
    (route [10, 13, 10, 3, 1, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c0f1f0c09270d170f1f0a17080a170f0817090f0f090a170f0a080a0f1f0a170f090f080a090c0d,
    0x0c0d0f170d0f170f0c0a0d091f0f1f0a0f17090a0d0f170c171f0a170c0a0d08170f0d171f1f0d0a,
    0x011f0f170a17]) (n := 45)
  decide +kernel

/-- 10 leaves below this path. -/
theorem tile0744 : Checked
    (route [12, 13, 4, 9, 0, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x010f170f0f0a090d17270d17170d09170f090b0d]) (n := 45)
  decide +kernel

/-- 21 leaves below this path. -/
theorem tile0765 : Checked
    (route [4, 9, 1, 6, 0, 8, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0a170d0f0c0f170d170d270c1717170c09171f170c09081f170f08090c0d171f0f0f080c0e0c0e,
    0x010f]) (n := 45)
  decide +kernel

/-- 41 leaves below this path. -/
theorem tile0909 : Checked
    (route [7, 8, 5, 4, 3, 10, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x091f080d0b0917170f170e090d0a0c0d172f170a09170e0f1f170a09170f170b09270a081f0e0c0e,
    0x1f0c17170d0a171f09270c1f0a0d1f1f0e17271f17090e0b091717170e090a1717170e0d271f1717,
    0x0117]) (n := 45)
  decide +kernel

/-- 28 leaves below this path. -/
theorem tile0960 : Checked
    (route [8, 0, 9, 4, 8, 7, 8, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x080c17170c0a0d091717170d0d1717170c170f0f0d0c081f0a090d0c0f170c0f0f0d0f0f0c0d080a,
    0x010f0f0c1f1f0d080f17170a0d271717]) (n := 45)
  decide +kernel

/-- 48 leaves below this path. -/
theorem tile0995 : Checked
    (route [1, 7, 8, 10, 1, 9]) := by
  apply checked (s := stream [
    0x0c0f0f0c0b17170d0f17170c0a0f0f0c0c171f0f0d0a0f0f0c0c08170f170c0b0f0f0c0c090e0a08,
    0x0f0f0f0f0a0c0e090f0f0c0f0c0f0f0c0f0f0c0c0e08170f0c0f0c0f170c0f0f0c0c0e090e0a0f0f,
    0x010f0f0f0f0c0c0e1f0f0f0f0f080c0e]) (n := 45)
  decide +kernel

/-- 32 leaves below this path. -/
theorem tile1020 : Checked
    (route [11, 8, 11, 2, 6, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f090a271709080d0c1f172f370827090d0c0b2f1709091f1f171f1f081f090d0c0a1f090b0c0d0b,
    0x010f0f0f0f0f0f080f080a0f0f09090d0c0b271f17171717]) (n := 45)
  decide +kernel

/-- 49 leaves below this path. -/
theorem tile1042 : Checked
    (route [1, 4, 5, 11, 6, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0c170e1f170c170e09081f170e17170c170e080b0c0d17170c1f170c081f1f0c0917170c1f090b0b,
    0x0b0c1f0f0d1f170d08170f0d170f0d0809170f0d170f0d081f2708090b17170c170e170d0f0f0817,
    0x011f1f091717080b17170c17170c08171708]) (n := 45)
  decide +kernel

/-- 29 leaves below this path. -/
theorem tile1085 : Checked
    (route [10, 7, 11, 12, 8, 6, 9, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x1f0f0f080f1717080d0c0b0f17170c0b09170f0c170f0c2f170c0b0d0f0f0c170f0c0b090c0e0b0c,
    0x010f1f0f170c17090c0b0f170c17170c170c]) (n := 45)
  decide +kernel

/-- 30 leaves below this path. -/
theorem tile1152 : Checked
    (route [11, 3, 1, 10, 12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x171708170d0b0e1f1f0f170c17081f0d0e0b1f1717080c1717081f17091f1709080c270d0b0e0c0d,
    0x010f0f170c170f170c0c080d171f17080b0f0f08]) (n := 45)
  decide +kernel

/-- 6 leaves below this path. -/
theorem tile1261 : Checked
    (route [9, 7, 4, 8, 9, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x010f0f0f091709080f0f0909]) (n := 45)
  decide +kernel

/-- 71 leaves below this path. -/
theorem tile1278 : Checked
    (route [10, 1, 7, 1, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0c0c0e0c0e0c0e171f0f0c0a0f0c1f2f170f0c1717170c0e0d0c0a1f170f0c0f170c0c0e0c0e0908,
    0x170c0e0f0c27171f17090a1717170c0e270f0c2f1f17090c0e0d0c0a0f0f0a171f0f0c0d0f0f0f0f,
    0x270f0f0f0f0f0c0c0e0e0c0e09080f1f0a1f17170f17170c0e0d0a0c171f0f0f0c0c0e0c0e091727,
    0x010f0f090f0f0f080f0f090f170f170c0c0e09080e0f]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
