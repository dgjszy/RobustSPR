import SPR.N8.Atlas566.Check29

/-!
# Kernel checks for 985 leaves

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

/-- 34 leaves below this path. -/
theorem tile0040 : Checked
    (route [3, 10, 1, 11, 12, 11, 6, 3, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c1f0d0a0f270a0b170f0d17170c0f0b0c0e2f170b170c0c170f17080f0b170f0a0d170c0a0908,
    0x010f170c1f270c170d0f0a0d17170f0d0a17170a0c091f0f090f0f08]) (n := 45)
  decide +kernel

/-- 47 leaves below this path. -/
theorem tile0041 : Checked
    (route [1, 10, 10, 1, 11, 12, 11, 6, 3, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f080c0d080d170f0b0f0a0f0d0f0a0f0d0d0a0f1f0a0f0b170c0f0f1f0f0d0d0e170b170c0a0c08,
    0x0f0f0f0c0d170f0f170a080e170b170c0f0d0d0f0f0f0c0d0f0d0a0c170f1f0c0f0b0a0f170f170f,
    0x011f17170f090f0b080f0d0f0a0d]) (n := 45)
  decide +kernel

/-- 31 leaves below this path. -/
theorem tile0067 : Checked
    (route [4, 6, 0, 3, 1, 4, 12, 11, 10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0f0d0f0a0f0d0f0a0d0f170f0f0a08170c0d170f08170d0f0c0f0d0f0a0d091f170e170b170c0b,
    0x010f0f170f0b08170c0f0f0d0f0c0f0a0a0d1f0f0e17]) (n := 45)
  decide +kernel

/-- 7 leaves below this path. -/
theorem tile0195 : Checked
    (route [12, 3, 8, 4, 11, 12, 6, 3, 2, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f170f1f1717090a0d080d08]) (n := 45)
  decide +kernel

/-- 49 leaves below this path. -/
theorem tile0402 : Checked
    (route [8, 4, 6, 5, 11, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0809170f0b170e17170b090c270a0f0d0d0f1f0817170b170e09171f081f0b0f0f080e0c0f0d0a0b,
    0x170f09170f0f080c0f170c090b0f0d0a0f170817170b09171708170e17170b170e090c170f0b0f0f,
    0x010f0f081f1717170a0d0c170f0f080c090b]) (n := 45)
  decide +kernel

/-- 25 leaves below this path. -/
theorem tile0552 : Checked
    (route [5, 4, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170b0b0f0f170b0b09171f090c170f170b09170c0a0d27170c270f0f0909270c0d0f270d170c0a08,
    0x011f0f170b0d1f0c0f17]) (n := 45)
  decide +kernel

/-- 64 leaves below this path. -/
theorem tile0595 : Checked
    (route [2, 3, 11, 1, 11, 9, 6, 7, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x090d0f17170f0c090d0c0d1f0f0f0d170d0c1f0f0f0d1f0d0c090f170d171717170c090d0d0c0e08,
    0x0c0e0d090c0d0f170d17170d0d170f09170c1f0f0c1f0f0c0817170c0f0b2709170f090f0f080c0a,
    0x0f08170c0d17170c0e170f0c170f091f1f080f0b0c0d1f0f0f080c0e0917170e1f170f08170c1717,
    0x0117170f0c0d0f0f]) (n := 45)
  decide +kernel

/-- 62 leaves below this path. -/
theorem tile0634 : Checked
    (route [2, 6, 10, 1, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f090e1f0c0a0a17170f170a0a0c27170f0c1f0a0d0c2f270c17170c090f170c0d271f0d0c0a09,
    0x1f0f0f0a170c0b0e1f080d0c171f0c1f0c1f0f0d1f0d1f0f0d0c09171f09170c170d170f0c0d0817,
    0x170f0f0a0d0c172f0c092727170b0c081f171f0a170f0e0d0c0d0f0f0a17090f170a0b1f0c170f0a,
    0x0117170e]) (n := 45)
  decide +kernel

/-- 37 leaves below this path. -/
theorem tile0637 : Checked
    (route [3, 0, 4, 6, 8, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x270c090e170f0f0c170c1f0f0a080e0f0f0c0f0f0c0a270f0f0a1f0b2f0c0e0d0917170f0c090a0a,
    0x011717092f17091f0f0c17081f170b090a0d0f170c1717091717090c17170c080a1f]) (n := 45)
  decide +kernel

/-- 13 leaves below this path. -/
theorem tile0706 : Checked
    (route [2, 3, 1, 6, 10, 1, 2, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0117170c17170c0c0f0a17170c0f0f0c0c080f1f0f0f0c0c0e0c]) (n := 45)
  decide +kernel

/-- 49 leaves below this path. -/
theorem tile0758 : Checked
    (route [3, 1, 7, 13, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c0f0f0e0f0b0f0f0b0c09170f170c0e0f0b0f0f080c0f0f0b170c270b091f0f080c0a0e0d0f0c0a,
    0x1717170a09170b170f170f090a0e170b170c0d1f0c0f0f091f0c0f0f090c170f170a0c0f0b171708,
    0x010f0f170c0a170f1f17090d0c0e170b1f0c]) (n := 45)
  decide +kernel

/-- 61 leaves below this path. -/
theorem tile0768 : Checked
    (route [13, 5, 4, 11, 11, 9, 1, 6, 0, 8, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f170b080b170f0a0f0c090f170a1f09171709170f09080a0b0d170f0f080f0f0808170c0d0a0809,
    0x0a1f0c09170f0e170c170f0c1f0b09080d0f0f0f0809170c0a1717170f0b0e0d170c170f0f0b0f0a,
    0x0f0f0c0f0f080f0c080d170a1f0f170e0f0c0f0f0f08090f0c080d1f0a08171f0e170c1f0f0c0f17,
    0x0117]) (n := 45)
  decide +kernel

/-- 6 leaves below this path. -/
theorem tile0769 : Checked
    (route [12, 4, 11, 11, 9, 1, 6, 0, 8, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0d171717270e090d0d]) (n := 45)
  decide +kernel

/-- 49 leaves below this path. -/
theorem tile0791 : Checked
    (route [1, 5, 11, 6, 7, 2, 4, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f08170c0f0f0817170c0b0f0f080a09170f0c170f0f0c0b090f0f0f08090a081f1708170c0c0a0b,
    0x0c1f17081f09170c0a0b170f0e270c17170c0827170c09171f0c0b2f170c170f0c0917170c0b0c0f,
    0x011f0f0c1f170f0e170c0b1f0f0c09170f09]) (n := 45)
  decide +kernel

/-- 71 leaves below this path. -/
theorem tile0810 : Checked
    (route [8, 10, 9, 4, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170f0e0c0e09170f0a0f0c0f0f0b170e170f0f0c0b0c0e0f0f0a0f0a17170b0f0f0c0c0e09080d08,
    0x08090f0f0d171f170e17170e0c0e0d270f17170c0e0c0f0f170c0e170f0c0c0a0f0f0a0f0c0f170c,
    0x0d17170f0f0c170e0e0d0c081f0f17170f0f080c0e0d0a170f0c170f0f0f080e0a0f17170c0e0c0d,
    0x010f0f090f1f17170f0c0c0e0d0a170f0f0a1f0f0e0e]) (n := 45)
  decide +kernel

/-- 81 leaves below this path. -/
theorem tile0860 : Checked
    (route [9, 8, 7, 0, 8, 2, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x170d170f0f0d0d0c170a0d171f0d170c0f0a0d0f0f270817170f0d0d0c1f0a0d17170d0d0b08090c,
    0x0d08170d08171f1717090d0b0f0f0f0d0d17170e0f0c0d0b170f0d0a0f0f0f0d0d1f0f0c0d0b0f0f,
    0x170c090d0f0f0d0a091717170f0c0d1f1f1f0d09080f0f0d0a17170c170a0e09080c17170d0f0f17,
    0x170c0f1f090f0a17170d0f0a0c0f0f091f09170a0f0f09170f170a090b170a0c08090f0f170d170f,
    0x0117]) (n := 45)
  decide +kernel

/-- 78 leaves below this path. -/
theorem tile0936 : Checked
    (route [8, 6, 10, 3, 1, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0f090d080a0f0f170a0f090a171709170d0f0a0a1f170f0a0a0f170a090f170a1709170d08080b0c,
    0x0c0d171f0c1f0b0f0d090f0f1709090a1f170d0f0a0f170b170f0d0a080f0f0c0f0f090f0d0a090f,
    0x0d080f170f0d0a270b0f0d09170f1717090d17170a0d270d170f0b1f0d080a1f090f170d0f0d0f0f,
    0x01170f0b0f090f0b0f0f0d0f0d0a170d170f0f090f0d0a0f0f0a0b170f170d0f0d0a0817]) (n := 45)
  decide +kernel

/-- 40 leaves below this path. -/
theorem tile0976 : Checked
    (route [7, 2, 4, 1, 0, 8, 7, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0a0f0f0d170d0f170f17090d0d1f0f0f090c0f0f090e170d0d0c0f0f0f0f08090d0f0a0f0b0a0e09,
    0x010f170d17170f0f081f170e090d0e0c0f0f080a0f170d1f0d0f0f0d0f1717090e0d0c17170c0f0b]) (n := 45)
  decide +kernel

/-- 57 leaves below this path. -/
theorem tile0992 : Checked
    (route [8, 7, 8, 10, 3, 1, 9]) := by
  apply checked (s := stream [
    0x170f170a17170d0d0a0c1f270f0f0c0c0e0c0e0f17170c0a0f0c0f270c1f1f0f0f0c0c0e0c0e0b08,
    0x1f0c170b090a0c170f091717170c0e27090d0f170f0f0c0c0e0c0c0e17170f08170c0a0f0c270f09,
    0x010f0f0b1f1717090f0f0f080f090a0b0e0f0c0a1f170f0917270c1f171f0e0d0817]) (n := 45)
  decide +kernel

/-- 16 leaves below this path. -/
theorem tile1067 : Checked
    (route [13, 3, 5, 0, 11, 3, 10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x011f1f1f0c171f17090c0f0f0d0f09170c0c17170c080a0e17170c170f0c0c09]) (n := 45)
  decide +kernel

/-- 21 leaves below this path. -/
theorem tile1086 : Checked
    (route [13, 9, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x1f0c17170909170c0f0f0d17170d0b170c171f0b0f170b09170c09170f091f0a1f170909170c080d,
    0x011f]) (n := 45)
  decide +kernel

/-- 12 leaves below this path. -/
theorem tile1229 : Checked
    (route [1, 9, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x01171f371f090a0d0f0f17080b1717080f09270b0b27090e]) (n := 45)
  decide +kernel

/-- 75 leaves below this path. -/
theorem tile1246 : Checked
    (route [4, 7, 6, 2, 8, 4, 7, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x090d0c0d17171f17090c0d0e0f0f0d1f0f170c170f0c0c0f0f090f0e0f0f080f0e0c080d0d0a090e,
    0x0c171f170b0b1f0f0c0a09080d0a090d0f0f0d1717170f1708080c1f0e0d0d171f1709171717081f,
    0x0d1f170c171717080a27090f0f08170917170827090e0c0d170f0c170f0c170f0e170c090f0f080f,
    0x01170f0f0d0d170f0c0f0f0c17170c0917170c1f1f0c0908170f0f0c080a]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
