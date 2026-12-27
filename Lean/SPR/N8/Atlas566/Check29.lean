import SPR.N8.Atlas566.Check22

/-!
# Kernel checks for 979 leaves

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

/-- 81 leaves below this path. -/
theorem tile0017 : Checked
    (route [4, 1, 11, 8, 10, 9, 6, 8, 0, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170b0f0f0a0f0b090c0b170d0f0f090f0f0a0b1717090f0d0f0a0f0d0d0f0f0a170b0c1f170a0808,
    0x0c0a0b170f0c0f0f0a090f170b170c170f0c090a170f0b0f0c1f0f0b0f0c0a0b090f0f0a1708170c,
    0x0b0f0a0d0f0f0f0c0f0e0e0c17170f0a0f0d0d080a0f170817170a170b1f170c0e0d170f0f0c0e17,
    0x0f170c1f090a0f0f0a090f0f170a0b0f0f0a090c17170c0f0f0c090f0f0a170c1f0f0c080b0f1717,
    0x011f]) (n := 45)
  decide +kernel

/-- 71 leaves below this path. -/
theorem tile0034 : Checked
    (route [1, 2, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x080f0d0f0a0f0b0f0d0f0c0f0b0f0c0f0f0f170c09080f0b1f0d170c0f0d0f0f0c0c170f0c0a0e0b,
    0x0b0f0c0c0b090f17090a080f17090d1f0d0f0f080f090f0c170b170a0f0d0f0d0f0c0c0e0f0f0f08,
    0x170a0f0d0f0d0f170f0d0d0f0f0f0f170d0c0c0f0d0d170f0f0c0c0f17170d0f0a0d0f0f080f0917,
    0x012717090f170d0f0f17090f0d0f0a0d170c080b170c]) (n := 45)
  decide +kernel

/-- 34 leaves below this path. -/
theorem tile0120 : Checked
    (route [11, 8, 12, 12, 2, 5, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x090b1f0f0f0c17080c1f0d0f0d0a09371f091f0b0817170917270c0f0f0c0b1f17091f0b090c0e0c,
    0x011717092727090c2f2f1f0f0b1f080f0d0a0c1f0d171f17090c1f17]) (n := 45)
  decide +kernel

/-- 61 leaves below this path. -/
theorem tile0148 : Checked
    (route [8, 2, 7, 8, 11, 13, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c0f0d0f0a0a090e170f0a0c0f0d0f0d0d0f170c171f0c092f0f0f090f0c0c0a1f0d1f0c0a0b0e,
    0x0c0f0d0f0a0f0d0d0b170f0f0c0c1f17170c0a090f0c171709170d0f170c0f0f0c0a170d1f1f0c0f,
    0x0f0c170f0c0a0f0d17170c0f0d0f170c171f090a0f0f0f080a0f0c0c0f17091717090c0f0f090f0c,
    0x0117]) (n := 45)
  decide +kernel

/-- 1 leaves below this path. -/
theorem tile0158 : Checked
    (route [3, 12, 4, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f]) (n := 45)
  decide +kernel

/-- 10 leaves below this path. -/
theorem tile0215 : Checked
    (route [3, 2, 4, 12, 0, 11, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f170f0c080f1f0f0c0e171709170c0e0d170b]) (n := 45)
  decide +kernel

/-- 49 leaves below this path. -/
theorem tile0285 : Checked
    (route [6, 4, 3, 4, 12, 7, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x17170c170e0b0f0d0f0a0d0f0f0f0f0f170c0d080d0827170e0f0d0f0a0d0c271f0a1f0e1f0c0b09,
    0x0d0f0d0f0a0d0f2f0f0a0d170c0b171f0f0b0f0a0d270f0e170b0c0e0f0f17080d17170c0f0f0c09,
    0x010f0f0f170c0d0d0f0f170c170c1f0a0817]) (n := 45)
  decide +kernel

/-- 57 leaves below this path. -/
theorem tile0353 : Checked
    (route [13, 5, 8, 11, 9, 12, 4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0a1f170c170b0c2f1f091f0b170f0c170b0c170d170a0f0d0d080e1f1f1f08170b0e170c170b0b,
    0x0f0f170c080c0d17170c170a170d0f0d0f0a0d171f17090d1f0b0f0f080f1f081f170c0917170c0b,
    0x010f0f0f08170c0d1f0f0d0f0d0f0c0f0a0d170f091f170a0f0d0d270b170c080f17]) (n := 45)
  decide +kernel

/-- 16 leaves below this path. -/
theorem tile0356 : Checked
    (route [5, 9, 11, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f1f0d1f0c171f17080d170f0c1f081f0b090f0f08171708090e1717090c0d]) (n := 45)
  decide +kernel

/-- 73 leaves below this path. -/
theorem tile0377 : Checked
    (route [5, 4, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170a081f0f0b0f0c0f0c0f0f08170c170a270c08090e0b1f0d0c170f0f09080a170d0f0a0f0d170d,
    0x0b0c170d170a080f170f0c08170f0f080c08090f1f1708170c0e0f0f0a170f0c170f0c0b1f0c170d,
    0x0c0e0b170a0c08170d1f170a1f17091f17090f0d0f0a1f170f0c1f090b080c0e170d090b1f1f0f0f,
    0x010f1f0c0f0d270917170f09080f0d0f0a1f17090f0f0c171717]) (n := 45)
  decide +kernel

/-- 37 leaves below this path. -/
theorem tile0514 : Checked
    (route [10, 2, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0b0c0b0c170f080f0a170c0d0f170c17171f0c1f0f0f0a0f0c170f0c080b0c0b0c17170d0f0c0d09,
    0x01170f170c0c0f0f0c1717170c0f0a0d1f170f0c0a0f170d1f0f0c0f0f0c0f0d0a08]) (n := 45)
  decide +kernel

/-- 70 leaves below this path. -/
theorem tile0573 : Checked
    (route [3, 12, 4, 8, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0d0d1f0c170b0c0e0f0f0f080f170f0e0f0d080d1717270f0c170a0d0e0f0b0c0d170f0c0d0a08,
    0x0c09080d170f0d171717170d0c08090f170f0c090a170d0f0d0d0f1727090d1f170e170b170a0f0d,
    0x0f170f0f0c09080d0d0f1f09170f0c17170c170d09080f170f0c090a170d0f0d0d1f0c0f0f0f0f0f,
    0x010f1f17170c0f0a0d0d170f0c0f0d0f0a0d0f0f]) (n := 45)
  decide +kernel

/-- 59 leaves below this path. -/
theorem tile0582 : Checked
    (route [2, 13, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0f0a0d170f0f0908170c2f0f0d0d170b0c0f0f170f08090d0f0c0d08091f0f0c0f0d0f0c0f0b0c,
    0x0d0f17170f08090d0f0a0f0c0f0c0d0f170f1f090c17170c170c170b0b0d170f1f0c090f0d0f0a0f,
    0x010f0f0d0f0d170d171717170c0c0f0a0d170d170d080f170f0d0d0f0f0f0c0f0d0d0f0b0c1f]) (n := 45)
  decide +kernel

/-- 16 leaves below this path. -/
theorem tile0632 : Checked
    (route [0, 13, 3, 1, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x01170f17170c0f0f0c090d0a1f17090f0c1f0f170f090c0d170c1f0f090a0d0a]) (n := 45)
  decide +kernel

/-- 79 leaves below this path. -/
theorem tile0659 : Checked
    (route [9, 10, 7, 13, 8, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c0d0a17170c170c0f17170e0f090a170f0f0c0f0f090a0d0c0d1f0f1717170f090a0d0d0c0b0e09,
    0x0f0f0c1f0a0d090f170c0f0f0a0f0c0a0f0f0a081f171f0a1f080d090b0e0d0c1f0f0f0a0f170a1f,
    0x0f090f0f0e0b0f0f0b0817170b090a0d0c0e0d0a0f1f0a27170f090b170f0c170f090a1f0f0a0817,
    0x01170f170a1717170c1f090a0e17170f090a0f170b080f2f0f09170b0a171f170b17090a1f0f]) (n := 45)
  decide +kernel

/-- 6 leaves below this path. -/
theorem tile0842 : Checked
    (route [5, 8, 4, 1, 2, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x011f270f0a0f091f0b0c170d]) (n := 45)
  decide +kernel

/-- 17 leaves below this path. -/
theorem tile0902 : Checked
    (route [12, 4, 8, 3, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x010f17081717091f1717091f1709080d0a271f090f1717170d0d0d2f2709080a0c0d]) (n := 45)
  decide +kernel

/-- 12 leaves below this path. -/
theorem tile0935 : Checked
    (route [1, 6, 10, 3, 1, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x01170f0f1f0a0c0f0f0a0d0f0f0a090f0f1f0a0c0b0a170d]) (n := 45)
  decide +kernel

/-- 37 leaves below this path. -/
theorem tile0942 : Checked
    (route [0, 4, 10, 1, 0, 8, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x090f0f090d0f0f0f0d0a0f0d0c170a0a0f170f0f0f0c0a0b0f0d0d0f170f0c0d0f0f090f0d0a0a09,
    0x010f1f0f0f0f0b0a0f0d0a0d0f0f0f090f090a170f170d0a17170d170a0a0d0c170f]) (n := 45)
  decide +kernel

/-- 31 leaves below this path. -/
theorem tile1217 : Checked
    (route [12, 6, 1, 2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x080f170d1f080b17271f080a090c0d1717270c2f080a09171f17270f090a170e0c0d1f0b17090b0b,
    0x01170f170c17170c080b171f0c0927171f27080a1f1f]) (n := 45)
  decide +kernel

/-- 32 leaves below this path. -/
theorem tile1219 : Checked
    (route [6, 4, 5, 0, 6, 8, 2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170f090b271709090b170f0c1f0f0c080f1717081f17090b0b090a171f0b170e1717170b0b090e0d,
    0x011f170b1f1f0b170e0d0f170f0817090b170f09170f0908]) (n := 45)
  decide +kernel

/-- 65 leaves below this path. -/
theorem tile1244 : Checked
    (route [13, 4, 0, 6, 2, 8, 4, 7, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170c0f17170b0b090f0f080f0f0b0f0c090a170f09270f0b27090b0f0f0b1f0f0c090a080a090d0d,
    0x0f0f080f0c17170e0f0c080a171708170f0817090e1f0f090b17170827091f0f0b17090b0c170f0b,
    0x17170e09270c0d0f0f0c270917170c17170f0c0a090e170f0c17170c0e1f170c1f170c170b0b0908,
    0x011717170d0d0f17091f]) (n := 45)
  decide +kernel

/-- 40 leaves below this path. -/
theorem tile1272 : Checked
    (route [1, 11, 6, 7, 2, 8, 0, 1, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0e0d0c17170f1f0a0b0a0f0f0d0f0c0f0f0f0c0e0d0c090817171f0c170b0a2f171f0c0e170b0c0b,
    0x012f171f0b17170f0c0d0c0a27271717170c0e0c0a09170f0f0b171f0b0d0a0f0f0d170c17170f0c]) (n := 45)
  decide +kernel

/-- 25 leaves below this path. -/
theorem tile1274 : Checked
    (route [12, 8, 11, 6, 7, 2, 8, 0, 1, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0d17170f0c1f090a0d0817171f0d170b0a0b170f0c170f0c090f0f0d170c170f0d170c09083f0b0c,
    0x0117171f17090d0a0f17]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
