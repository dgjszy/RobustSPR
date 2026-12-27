import SPR.N8.Atlas566.Check32

/-!
# Kernel checks for 954 leaves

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

/-- 76 leaves below this path. -/
theorem tile0240 : Checked
    (route [5, 11, 6, 3, 4, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f0c1f090b170f0f0c0b170d0a17170c170f0c0b170f0c0f0f0c0b091f170c170e170d0a0b090c,
    0x170c0f170c090b0f0f0c17170c0b170d0a17170c17170c0917170c170e0b17170c170e170d0a0b17,
    0x170d0a0b1f1f170d0a0f0f0c17170c0b0f0f0c170f0c0b0917170c17170c091f0d0a0b090f0f0c17,
    0x01170f091f0f09170d0a0f170c0f170c0917170c17170c090b0f0f0a170f0b0c]) (n := 45)
  decide +kernel

/-- 35 leaves below this path. -/
theorem tile0274 : Checked
    (route [12, 6, 13, 3, 4, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c080f0f0f0f0c080817170b0c090a0f0f0f0f0f0c080d08170c0f0f0f170f0c080d08170c0a0b0d,
    0x01170f0f0f0f0c080f0c08170f0c0f0f0f0c08170c0b09170f0f0f0c080f]) (n := 45)
  decide +kernel

/-- 9 leaves below this path. -/
theorem tile0291 : Checked
    (route [5, 10, 4, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01170f0d2727090f0f090d0f170d0f0c0c0e]) (n := 45)
  decide +kernel

/-- 21 leaves below this path. -/
theorem tile0308 : Checked
    (route [1, 0, 9, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1709271f170f0c170817170c0b0c0e17172f0c0e090d1f0f090b0f17170f08170b0d0e170b170c0c,
    0x0127]) (n := 45)
  decide +kernel

/-- 15 leaves below this path. -/
theorem tile0441 : Checked
    (route [7, 12, 3, 11, 6, 8, 9, 2, 3, 8, 10, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0f170f0a0d08090f0f17090f0c0f0a0d0c171f09170d1f0c1f0a0d]) (n := 45)
  decide +kernel

/-- 27 leaves below this path. -/
theorem tile0443 : Checked
    (route [13, 8, 9, 2, 3, 8, 10, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0f0c0b1f0d1f0f0d170c170f0c0f0f090f0c0a170f0c0f0a0f0d0f0a0d0f0c0b08170f0a0d0f0c,
    0x010f1709170c0f170f0f0c090f0a]) (n := 45)
  decide +kernel

/-- 51 leaves below this path. -/
theorem tile0501 : Checked
    (route [2, 11, 3, 6, 7, 1, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c0b0f0a0d080f1f080f0c1f0b0c090d17170c171f0809170a170d170d170a0d1f0f0c1f090d0c,
    0x0a0d170f17170d0c0f0f0c0d170f0d0a0d170f0d17170d0c0d09170f0f0f1f0c0f0a0d080f0f170f,
    0x01170f170c1f0d1f0a0d170f170c0d0f170d0c1f170c]) (n := 45)
  decide +kernel

/-- 44 leaves below this path. -/
theorem tile0580 : Checked
    (route [3, 7, 11, 8, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d171f0c0f170d17170c0d0c0e090f170d0f17170f0c090d170c0d0f0f1f0c090f0f0d170d0c0e0a,
    0x0d0d0f170d0f0e0e0f170d0f1717080d0d0c0f17170d0d1f17170c17170c08170f090b0d0f1f0d0c,
    0x010f0f0d0f17170c]) (n := 45)
  decide +kernel

/-- 35 leaves below this path. -/
theorem tile0703 : Checked
    (route [0, 6, 9, 3, 1, 2, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0e170b0c0d0f0f0f0e170c0d0a1f17170f0e0d170b1f0c0e170f0c0a0c09170f1f090f0f0c0c0e0c,
    0x010f17170e170c0f0a0d170f0c0c0f0f0f0c0d17170e2709170b1f171709]) (n := 45)
  decide +kernel

/-- 66 leaves below this path. -/
theorem tile0729 : Checked
    (route [13, 5, 7, 8, 9, 4, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0a0f0b1f0f09170f080c0e170f090c1f1709170b0f0f090a17170c0f0f090a080d17170c0b0b09,
    0x170c080a0f1f0b0f0f090a0f0f0b170a0917170a1709170f090a081f170f0a1709170f0a080d0c0f,
    0x0f0f1708170c0e0c0f0f080f0c1f0b17270b090f1717090e0c080f1708170c170c170f1708170c0e,
    0x010f170a170c170f0c1f0b09]) (n := 45)
  decide +kernel

/-- 39 leaves below this path. -/
theorem tile0732 : Checked
    (route [6, 10, 3, 1, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0a0d0b0f170d170d170b0f0f0d0f0f0c1f0b0d0a081f17170f0b0d0a370f0f0d170f0b0d0a08090c,
    0x0117170f090f0b0a1f172f0d0a081717170f0d080c170b090f0f0d1f17170c0a0d170f0f170c]) (n := 45)
  decide +kernel

/-- 21 leaves below this path. -/
theorem tile0781 : Checked
    (route [4, 3, 9, 1, 6, 2, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f080f0f0c1717170e170c0d170a09170f0c0c0f17170f0c09170a0d170c0817170f0f0c0c0e0c0e,
    0x0117]) (n := 45)
  decide +kernel

/-- 80 leaves below this path. -/
theorem tile0782 : Checked
    (route [11, 3, 9, 1, 6, 2, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x090c0e0f170f08090f0c0f1f17170c170e090f0f080a0d171f0f0f0c1f0e090f0f0e0a0d0c0e080c,
    0x090d0a08170f17170c0f0a09170c0d0f0f170f170808090f0a0d170f0e0f17170c0f0f0c0e170a0d,
    0x0c0f0f08170c1f0f170a0c0f0b17170f080e0c090f0f090f0f17080f0e090c0e0d0f17170f0c170e,
    0x01170f0f0c080f0f0c170f0f080c0f0b0f1717080d0c0f0f0f080c0e0d090f0f0f0c0f0e090a1f17]) (n := 45)
  decide +kernel

/-- 47 leaves below this path. -/
theorem tile0802 : Checked
    (route [12, 0, 2, 4, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c0d171f1f0c1f0e0d0f0f0d2f0f170c0e0d0c090f0f0f0817090d1717170c0f170c0e0d0c0b0b0e,
    0x170c0b09171717170c170e0d1f170e0c0d0f1f170e0d17171f0d0b0c091717170c1f0e170f0c1f0e,
    0x011717170c0f0c0d17170d172f0d]) (n := 45)
  decide +kernel

/-- 57 leaves below this path. -/
theorem tile0895 : Checked
    (route [8, 2, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x2717270f0a0d09170f0f0d171709080d170f0d0a0c0d170f0d1717170e0f0f0e080d0d170a0d0c08,
    0x0f0d0c090f0e0e0c0f1f09170f0d170d0c0f27091f0f0d170d0c0817171f0c170d090a17170c0e0f,
    0x010f0f170d0d17171f0c09170a0d0f170c0e0f17170d0d0f170f0c0d0d17171f170a]) (n := 45)
  decide +kernel

/-- 7 leaves below this path. -/
theorem tile0905 : Checked
    (route [12, 11, 8, 3, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0117170f0f080a170f0f080a0c0d]) (n := 45)
  decide +kernel

/-- 11 leaves below this path. -/
theorem tile0923 : Checked
    (route [11, 1, 7, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x01171f0f1f0d0f1f0d0f27170d0a0b1f09080c0a1709]) (n := 45)
  decide +kernel

/-- 65 leaves below this path. -/
theorem tile0959 : Checked
    (route [1, 0, 9, 4, 8, 7, 8, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x1717170d0f0a0d270f0f0d170c170d09270a0d0f170d1f0d1f1f170f0c0f170c0d090e270a0d0c0a,
    0x0a0e0f0b0d0c27170b09170f0f0d0c0f170d0f170d0c0817170d0f0b1f1f17090f0b0d0c090a0d0c,
    0x0817170a171f08170b0c0d1f17170d0f0b0d090a1f1f17090f17091f0d0a0d17170a0f0b1f170f27,
    0x01171f170b17090d1717]) (n := 45)
  decide +kernel

/-- 61 leaves below this path. -/
theorem tile0994 : Checked
    (route [0, 8, 10, 1, 9]) := by
  apply checked (s := stream [
    0x170f0d0c0f0f0c0c0e0b0a0917170c17170a170f0c0c0a1717170c0f090a0f0f0a0f0c0f0c0c0b08,
    0x0d0a0c170f0c0c0917170917171f0f0d0a0c0b0f170d0f0c0f0c0c080e0a171f0c271f0c171f0a17,
    0x0f0c1f170f0c0c0a1717170f0d0a0b170c17170c0f0f0a0c17171f0f0c0a0c0f0f0c0c0b17171f0f,
    0x010f]) (n := 45)
  decide +kernel

/-- 29 leaves below this path. -/
theorem tile1041 : Checked
    (route [4, 6, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x090d170b170c27170c1f170c09171708170e1f0c1f170c0b171708170e170c2f0b090d170b170c08,
    0x010f1f170e170c0d1f170e170c2f170b170c]) (n := 45)
  decide +kernel

/-- 67 leaves below this path. -/
theorem tile1043 : Checked
    (route [8, 4, 5, 11, 6, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x090b08271717080f0f080b0c0e0d170f091f170c0a17170c170d1f170c0817170c0e0d1f170c0b0b,
    0x0f0c0f0d0a090f0f08170c170f0c0f0d0a1f170c170f0c0f0d0a090c1f170d17170c0c1f170d270c,
    0x0b170e17170c170b170e080c17170c0f170c091f170b0b171f08170b0c170d1f1f0d1f170d0b1f0f,
    0x0117170817170809171f080b1f17]) (n := 45)
  decide +kernel

/-- 52 leaves below this path. -/
theorem tile1162 : Checked
    (route [11, 9, 3, 12, 0, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0c090b1f0d0d0f0f0f1f0c0d0d171f170d0a171f171f0c1f0b1f090e0a1f0d0c0d173f0c1f090b09,
    0x27090e0a1f1709271717081f0b171708170b091f0e0a0c0e0c17172f170d0a0c17170817090b171f,
    0x010f0f0f17080d0d172f1f090a1f170f0f0d1708170f0c0b]) (n := 45)
  decide +kernel

/-- 39 leaves below this path. -/
theorem tile1211 : Checked
    (route [1, 2, 7, 11, 8, 6, 9, 7, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x2f170c17170c091f1709270c0e1f170c17170c090b0b0d0d0f17170c0d1f0d17170b1f0c170b0d0c,
    0x011717170c0f0b0d170f0f0c0e1f0c1f0b171f0e170c171f0b170c0827170c0f0f0b170c0809]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
