import SPR.N8.Atlas566.Check44

/-!
# Kernel checks for 998 leaves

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

/-- 38 leaves below this path. -/
theorem tile0007 : Checked
    (route [1, 11, 1, 11, 3, 9, 6, 8, 0, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0d0a0f0f0a0f0c0c0f0f0b0f0d0f0f0a0c09170f0c170f0a0f0d0d0f170a09170c0b0a170f0c0b,
    0x011f0f0b0f0f090f0b0c170f0b0f090f0b1f0f0b0f0b0c170d0f0d0d0f0f0b0f0d170f0c]) (n := 45)
  decide +kernel

/-- 67 leaves below this path. -/
theorem tile0042 : Checked
    (route [8, 10, 10, 1, 11, 12, 11, 6, 3, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f0d0f0c0a0f0d0f0a0d0f0f080f0c0f0f0f090f0c0e170b170c170d0d0f17080f0c1f0d0a080c,
    0x0a081f1f0f0a0f0d0d0f0f0f0f09170b0808170f090f0b170d270a0d0c0e0f170c0f0f1709081f0c,
    0x0f170f0b080f0f0c170b1f0f0b0f0f0f080a1f0917170c0b0c0e170d0d0f0f0f0f0f0c080d08270d,
    0x010f0f0f0f0f090a080f0d0f0a0d]) (n := 45)
  decide +kernel

/-- 74 leaves below this path. -/
theorem tile0084 : Checked
    (route [11, 11, 1, 3, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x17270f0d0d170b170917170f0e0f0c0f0d0d1f09170b0c0b1f0f09171f0f0d0a17090c0f170c0b09,
    0x0c170b0a1f0f0c0f0d0f0d0f0a0a1f1f0f0c0f0d0f0a0a0b1f0d171f0f0b0f0a0a170d090c170d0d,
    0x0b0d0a0f0f0f0c170b0a090c1f0f0f0a170d0c170d170f0a0f0d0f0d0b17170f0a0a0f0d09170f0f,
    0x01171717170b0c0a170f0b0927170f0c1717090f0f090c1f0f0b0f0c]) (n := 45)
  decide +kernel

/-- 47 leaves below this path. -/
theorem tile0111 : Checked
    (route [2, 5, 6, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f090f0b0c170f0f0c0c09170f090f08170c170b0c170d0c1f0f0c0d091f170d17090f0c0f0c0c,
    0x170c170b1f0c170b0c170d0c170f0c0d170f170c0c170f0c170d170c0f080c170d081f1f170d0c17,
    0x01171f0f0d0c2f17170c170b0c17]) (n := 45)
  decide +kernel

/-- 19 leaves below this path. -/
theorem tile0122 : Checked
    (route [0, 8, 9, 5, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f1709171709171f0c2f090c0e171f1f170d0a170f0d0b170c170f0c170b0f0c090e0c170d]) (n := 45)
  decide +kernel

/-- 64 leaves below this path. -/
theorem tile0147 : Checked
    (route [1, 2, 7, 8, 11, 13, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170a17170b090f0f090f0b0c1f17090f0c0b0d1f1f0c1f170c09170d170a0f0d0f0d0d170c0e0a0b,
    0x0f0c17170c170f0c0f0d0f0a0a0e1f270c1f0b09170f090c0f0d0f0d0d0f0f090f0c0f0d0f1f080f,
    0x090c0f0f0a0f0c0c17170c0f0f0a090f0f0a17090c0f0d0f0a0f0d0d1f1709170f090f0b0c170c0f,
    0x01171f0a0f0f0a1f]) (n := 45)
  decide +kernel

/-- 1 leaves below this path. -/
theorem tile0211 : Checked
    (route [3, 12, 4, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x012f]) (n := 45)
  decide +kernel

/-- 46 leaves below this path. -/
theorem tile0228 : Checked
    (route [2, 0, 4, 11, 12, 8, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x090e08170b0f0f0c0f0f08170f0b0c090f0b17170c0f0b0f0f080f17080c1f0b090f0b0c0e0f0d0d,
    0x0f0f0f0c0f0d0d0f0f090f0b0f1f0f0a0d17170a0c170f0c0b17170c0f0c170f080f0c0a170f0c0b,
    0x010f0f0f0f0f0f0c0d080d08]) (n := 45)
  decide +kernel

/-- 13 leaves below this path. -/
theorem tile0361 : Checked
    (route [10, 2, 8, 3, 4, 12, 0, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0117270c170f0c17170c0f0f0a0f0c17170c170f0c0c0e0b0d0c]) (n := 45)
  decide +kernel

/-- 64 leaves below this path. -/
theorem tile0581 : Checked
    (route [10, 7, 11, 8, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0d0f17080f170f0f08080d170a0c0e0f0f0f0d0d17170f0e0f0c170f0e0f0c08170a0d0d0c0b09,
    0x0e170f080f0a0c0d0b0f0f0f0d0d170f0c170f0e0f0f0f0b090c27170e170f0f0b090c08170f0c0a,
    0x170a0d0d0f170d0f0e0e0f170d0f0f0f08170c0d0d0c0f170c0f0f170d0d0f0f08170a0f0f080f0a,
    0x010f0f0d0f171f0c]) (n := 45)
  decide +kernel

/-- 33 leaves below this path. -/
theorem tile0597 : Checked
    (route [11, 9, 3, 11, 1, 11, 9, 6, 7, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1708170b0a0f170c090d170b080f1f1f080a1f09170b090d1f1709171f0c270908171f081f09090e,
    0x01170f170d1f09170b0d1f0f17170c0a0f170c090d170b1f0f17]) (n := 45)
  decide +kernel

/-- 80 leaves below this path. -/
theorem tile0674 : Checked
    (route [9, 6, 7, 8, 2, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x081f170c0f0f09170c080e1f170c0a090c171709170f0a170c170f0a0917170f0f0c0c0e0c0e0c0b,
    0x0c0d17171f0c0d17170c0a08091f0f0a170f0a170e170f0e170a0c0e17170f0a0f0f0a0c0e080f0f,
    0x0c0f170c0f0e1f170e1f0a0c0d170f0c0f0f0c0f0e0f170e170a0c0d08170f0c0f0f0a1f0f0f090e,
    0x011717170d17170e0c0d1717170c0d091717170c0e0f170d0f0a090c17170f090f0f0c0c0e0c0f0f]) (n := 45)
  decide +kernel

/-- 6 leaves below this path. -/
theorem tile0693 : Checked
    (route [4, 13, 8, 7, 9, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x01170f170f09170a0d0d170c]) (n := 45)
  decide +kernel

/-- 56 leaves below this path. -/
theorem tile0833 : Checked
    (route [4, 1, 11, 9, 7, 6, 8, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0d0c0e0f1717170f0c090e0d1f0c0f1f0f170f0f080c0d090d0f1717081f0c0f0f0c0e0d0c0e0a08,
    0x0c170e090e0c0d0a0f1f1f090d0f1717090e0c0f1717090d170f0c0f0f0c170e170f170c170b0a09,
    0x011717090f17090c1f0f1f1f090d0c0e0f0f0c170f0c0f0f0f08090e17170f0f]) (n := 45)
  decide +kernel

/-- 69 leaves below this path. -/
theorem tile0849 : Checked
    (route [7, 3, 4, 1, 9, 0, 0, 8, 2, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x17170f090f0f0f080a0f090b0d0c1717170b0f090f0d0c0f0a0f0d0d0a0f0f170f0e0c0f090a0b09,
    0x0d0f0f091f0f1f0b090c0e0f0f081f17090e170b0b0d370f0a0f0d0d0c0a1717170d1f0b17090c1f,
    0x0f0f0b0c1f090c270a170d170d0d0f17170f0f090c080d2f0f0a0f0d0f0a0f0d0d0f0f0f0f1f0908,
    0x01170f0917171f170b0c1f170b090d0c1f17]) (n := 45)
  decide +kernel

/-- 55 leaves below this path. -/
theorem tile0863 : Checked
    (route [8, 0, 9, 1, 4, 7, 8, 2, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0f0d170f0e0c0d170f0f0c0d0f0f0d0f0c0d170f090f0f0d0f0d0c0e080f170d0f0f0d170d080a0b,
    0x0c0d090f170f0c0d0a0f170d0f0f0d170c0d0f0f0d0a0f1f0d1f170c0d0f170d0a09080b0f0f0d17,
    0x010f0f090f0f0f080d0f0f0d0a1f1f0a090b170f0f0c1f0c0d0f0f0d0f17]) (n := 45)
  decide +kernel

/-- 74 leaves below this path. -/
theorem tile0918 : Checked
    (route [0, 10, 8, 3, 4, 1, 7, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x1708170d0d17170d0d090b1f1f0f0f0a0d0a370f1f0d0f170c0d0a0827171f08170f0d0d0a090e0c,
    0x0a17270f170d170d0a0d0f0f0f0c0a0f0d0d09171717170d0a17170d0a0d0f17170c0a170d0d170f,
    0x0d0d1717170d0a09080a0f0f17170d0a0d0f370a0d0f170f0a1f0d0d170f0f0c0d0f170c0f0d0d0d,
    0x01270f090f170f0f090d0d0f170f0d0a17090d0f171f0d0d1f170d0f]) (n := 45)
  decide +kernel

/-- 40 leaves below this path. -/
theorem tile0922 : Checked
    (route [7, 8, 10, 4, 1, 7, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0d170f170d0c0f0d0d0f170d0f0f0a17170e0c1f0d0d080f0f170d0d17170f0d0c0f0d0d090a0b0c,
    0x011f1f1717170a0d2f090a0b0f0f092717090a2f1f170d1f0f0f090d1f0f0d0e0c0a171f0b090f0f]) (n := 45)
  decide +kernel

/-- 13 leaves below this path. -/
theorem tile1075 : Checked
    (route [10, 10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x010f0f0c0f1f0c170f0c170f081709170f0c170917080c0e0c0b]) (n := 45)
  decide +kernel

/-- 31 leaves below this path. -/
theorem tile1088 : Checked
    (route [10, 0, 1, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0b0c1f270c171f0d170a0d0c0d0b0f170c0f0f0c17170f170d0b0a17170c17170b0f0a0d0c0d0b09,
    0x010f1f0c0f170c170f0e17170e17170a171708170e0e]) (n := 45)
  decide +kernel

/-- 8 leaves below this path. -/
theorem tile1114 : Checked
    (route [1, 2, 0, 8, 9, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x010f170c1f0b27170c0c2f1f0f0c0c09]) (n := 45)
  decide +kernel

/-- 17 leaves below this path. -/
theorem tile1125 : Checked
    (route [1, 11, 3, 2, 1, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x011f170f170c170927080a0d17171f0f170c0d0a0f2f0f0b17090c0e1f090c0e1f0b]) (n := 45)
  decide +kernel

/-- 54 leaves below this path. -/
theorem tile1295 : Checked
    (route [2, 11, 6, 1, 9, 0, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x170c0e170b0d0c08171f17090a1f0f0c270d1f0b0c1f1f170b1f090a0f170f0c0d170d370d0c0809,
    0x0f170d270f1f0a171f0a0817270a090d0d1f171f0c170b1f090a171f0c17090e0b0f1f0d1f0d1717,
    0x010f170d1717091f0b1717170c0a1f090e0d17270a271709170b0d0c]) (n := 45)
  decide +kernel

/-- 29 leaves below this path. -/
theorem tile1303 : Checked
    (route [4, 6, 2, 1, 7, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0c080d0f0c0f0f0c170c0f17080f17080c0f0f0c1f0c0f170c170c08090d0f17090f0f080c0c0e0e,
    0x010f17081f0f0f0f0c090f0c17170f0c090f]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
