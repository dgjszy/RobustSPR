import SPR.N8.Atlas566.Check43

/-!
# Kernel checks for 958 leaves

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

/-- 47 leaves below this path. -/
theorem tile0109 : Checked
    (route [11, 8, 7, 11, 13, 8, 10, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f1f090c170f0d270f0d09171f0f0a0b0f0f0f09170a0f0f0c080b09170d0c0c0b0f0d0f0a0f0d0d,
    0x3717171f0a1f080b0a0d0f0f091f0f170c17081f170f0f080a0b0f0f0c080a0d0b090c0c0f0f0917,
    0x010f0f17090c0f1f0a17270a091f]) (n := 45)
  decide +kernel

/-- 2 leaves below this path. -/
theorem tile0157 : Checked
    (route [5, 4, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f170d]) (n := 45)
  decide +kernel

/-- 40 leaves below this path. -/
theorem tile0159 : Checked
    (route [0, 10, 12, 4, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170c0f0d0a17170e170b170c0b0d17170a0f0c0f170a170b0f0c170f0b170d0f0c0a0d270b09170c,
    0x010f0f081f0f0b170f080a170c1f0b0d170f081717090f0b170c0f0f0c0e0e170c17170f0c170e0e]) (n := 45)
  decide +kernel

/-- 26 leaves below this path. -/
theorem tile0253 : Checked
    (route [11, 11, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0a0b1f1f1f17090a0b090f170a1f17091f081f170d0a0b170f091f1709170f0d27090a0b090c0d0b,
    0x010f0f090f170d171f170f0d]) (n := 45)
  decide +kernel

/-- 45 leaves below this path. -/
theorem tile0331 : Checked
    (route [8, 6, 5, 13, 12, 9, 4, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170c1f09170f0c0b1f0f0c17170c2f09170f0b0c0e0a0d081f0c171717080a170c170f0c0b0f0c0b,
    0x170f0c170b0c4f0f0f081f0c1f170c09170f08170c0b0a17171709170c0e1f0b0c0d1f1f170c0a17,
    0x010f17170f0c170b0a0d]) (n := 45)
  decide +kernel

/-- 11 leaves below this path. -/
theorem tile0343 : Checked
    (route [4, 10, 2, 12, 4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x012f170b170c0f1f081f170c170e0f0d0d170b1f0c0e]) (n := 45)
  decide +kernel

/-- 4 leaves below this path. -/
theorem tile0509 : Checked
    (route [5, 4, 3, 2, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01170f0c17091f0a]) (n := 45)
  decide +kernel

/-- 60 leaves below this path. -/
theorem tile0539 : Checked
    (route [10, 9, 11, 6, 7, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f08170a0d0d0b0f0f0c0f170f0a0f0d0d0f0f0c0f1f0d171f0a0f0f0a0c080e0c0b1f170c0d0c09,
    0x0d0c0b0f170c0f0f0f0c0c17170f0c0c0f0d0f0a0d0b170f0c0d0c080f170c171f0c0f170e170c17,
    0x010f1f1f0e0b1f17170e0f0a0d0c0f0f0c1f0d170f0c0d0c0f170c0f0f0a170f0a0e1f0f0f0f080d]) (n := 45)
  decide +kernel

/-- 34 leaves below this path. -/
theorem tile0568 : Checked
    (route [1, 0, 10, 11, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d1f170c0e0d170f170e0d0c0d0f17170c1f1f1f0f0d0d0b0c0d1717170e170c0d0f0f0d0c0d0a0b,
    0x011f170a270c0f0f170c171f0f0f0d1f080c0b0c0d1f170d1f1f170c]) (n := 45)
  decide +kernel

/-- 70 leaves below this path. -/
theorem tile0638 : Checked
    (route [10, 0, 4, 6, 8, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f170f0a170c0e0d08170f0f090f0f0a0d170c0e17170f0a170c0e0d090f1f170c0e270f0a090a0a,
    0x0f170a0c0f170c0b0e091f17170e170a170f0a0c0e0f0f0a171f0d170c0f0f0c0a0e090f170d170d,
    0x1f080a0d0f1f0a370d17270a090f170a2717090d0c2f1709172717090d0c0b0e27271717090a0d27,
    0x011717170a0a17170c170b0f170a170c0f0f0a09]) (n := 45)
  decide +kernel

/-- 24 leaves below this path. -/
theorem tile0675 : Checked
    (route [13, 7, 8, 2, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c0d17170d0f0c170f0c17170d170c1f0a17170c090f0f090c0e0d0b170c1f17090f0a170c0f0c0a,
    0x01170f1f0f090e0f]) (n := 45)
  decide +kernel

/-- 82 leaves below this path. -/
theorem tile0698 : Checked
    (route [6, 9, 0, 8, 10, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f0d170c0d0f170d0f0c0d170f0d0f0c0c0f1f0c17170c0f0f0c0c0c170f0a0d170f0c0c090a08,
    0x0c170c0c0f170a170c0d0b1f0f0c0c17170c1f0f0f090f0c0c17170a0d0b170f0c0c090f0f170c0c,
    0x0f0a0f0c0d0f0f0c0c0f0f0f0c0c170f0c0d170f0c0d170f0c0c0a0917170c17170c0a1717091f1f,
    0x0f170d170c0c17170a170c0d170f0c0c170f0f0c0d1f0f0c0d0f1f1f0c0e0c0a270f0f0a0f0c0c0f,
    0x01171709]) (n := 45)
  decide +kernel

/-- 38 leaves below this path. -/
theorem tile0709 : Checked
    (route [10, 1, 6, 10, 1, 2, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c0d0f170d0c171f0d170f0d0c090f170f0f0c0c0e0c081f1709170f090c0f0f0f0f0c0c0e0c0a,
    0x010f170f0c0f0a0d170f0c0c0f0f0f0f0c0c0e0c1f170c170c0f0f0f0f0c0c0e0c090f17]) (n := 45)
  decide +kernel

/-- 52 leaves below this path. -/
theorem tile0823 : Checked
    (route [11, 11, 2, 0, 6, 8, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170c1f0c080a0d0f1717170d0c0d170f0f170c090f0a0f0f0f08090f0f08170e0c1f0a080d0c0e09,
    0x0d170c0f0f0817170e0c171f0f0c090c0f0f0d1f170f0e0d0c0f171708090f0f080c0c081f0f0c0f,
    0x010f0f0c0f170c170f0e17170e0c080f0f0f08080a0d0f17]) (n := 45)
  decide +kernel

/-- 50 leaves below this path. -/
theorem tile0831 : Checked
    (route [2, 7, 6, 8, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f08170e0f0a080d0c0e090c17170817170c170f0c1f170c081f170c0c090f1f0f0f0c0c0e0c0e0c,
    0x170f0e090c080f0f0f0c080a0d090f0f170c080f17170f0c080d170c0f0f0f170c080d0f0f170c0f,
    0x010f0f0f08080f0f0c0f0f0f080c0f0f080f0e0f]) (n := 45)
  decide +kernel

/-- 25 leaves below this path. -/
theorem tile0834 : Checked
    (route [11, 1, 11, 9, 7, 6, 8, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x090e0d0a1f170c0f1717090f0b0a0f17091f0f170a09080a0d17170c1717091f171f09080a0d0e0c,
    0x0117170f1717090a170f]) (n := 45)
  decide +kernel

/-- 69 leaves below this path. -/
theorem tile0843 : Checked
    (route [3, 12, 8, 4, 1, 2, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x1f0b170f0d0f0b1f170f0d0a0f0f0f0a0a081f0b0c0f0b09081f170f0d0c170f0a090f0f090a0d0a,
    0x0f0b0f0a0d0f1708170b0f09170f0d0a0f0f0f0d0a0b0c0f0f0f0a0a0f0f0b0f0f0a0f0b0a0c0808,
    0x0d170f0e081709080a0c170b17090f17170f0f090f0a0d080f0b0917170f090f0b170a0f0a0d170f,
    0x010f0f080f09170b1f170f091f0d0f170817]) (n := 45)
  decide +kernel

/-- 56 leaves below this path. -/
theorem tile0961 : Checked
    (route [7, 9, 4, 8, 7, 8, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x171f0c17170d17270d0c090a0e0d0c0f170d17171f0c090d0f0f0d171717270c170a090e0d0c0a09,
    0x0d272717170b0f0b0d0a090f0f09171709270a0d1f17090f27090a0f0f08171f08170b0c270f0b09,
    0x011717170f0f0a0d0809170f0f0d270d090c0f170c0a0f1f0d17170a1f170a0c]) (n := 45)
  decide +kernel

/-- 57 leaves below this path. -/
theorem tile1036 : Checked
    (route [1, 8, 10, 3, 1, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0c0f1f1f080a1717080c1f1f0c0b0d0c0e0b171717170e0d170c0e1f0f0c08171717080e0b170c0c,
    0x1717080b0c0e0d0c170f0c37171f170c170f081f0c0b0d0c0e08171f172f1f0c0e0d0a1f08271717,
    0x0117171f0c2f080a0f17170c0d0f0f0b0f0c170f0f08170f0f080b0f0d0d0a1f1f08]) (n := 45)
  decide +kernel

/-- 16 leaves below this path. -/
theorem tile1050 : Checked
    (route [12, 0, 13, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x011f0f1f170f0c0c0d170f0c0827170c0b0f17170c0d1f08170f0c0b090e170c]) (n := 45)
  decide +kernel

/-- 11 leaves below this path. -/
theorem tile1073 : Checked
    (route [12, 3, 8, 7, 11, 3, 10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x010f0f1f08171f080f0f0c0f1f0f0f080c0d080a0c0d]) (n := 45)
  decide +kernel

/-- 7 leaves below this path. -/
theorem tile1110 : Checked
    (route [12, 4, 8, 9, 4, 11, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x010f0f092f1f090b1f171f0c0a08]) (n := 45)
  decide +kernel

/-- 57 leaves below this path. -/
theorem tile1182 : Checked
    (route [6, 4, 12, 11, 2, 3, 8, 6, 9, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170c0f0d0d17170c1f090b1f0c1f2f1709170d0d1f170c0c08170f081709170b1709170b170c0b09,
    0x0c0b1f0c0d1f1717080c17170c17170c090b370c1f0d0d17170c17170c09170f090b170c0b081f17,
    0x010f0f0f0f0c0d081f170c1f170c0b170d170d0d1f170c2f090b1f0c1717170c1717]) (n := 45)
  decide +kernel

/-- 75 leaves below this path. -/
theorem tile1199 : Checked
    (route [6, 0, 11, 8, 6, 2, 7, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f0f170c1717170c090d0f0f0c1f0d0a0d172709170a170d0d170f0c171f170b09170f0e0c0d0d0c,
    0x1f090d0d17170d1f090b17170d370d0c0b1f0f0f0c0d0f170f0c0f170b080d0f1717080d0c0d0a09,
    0x0d0f1708170c0d0a0f0f0f0c0f0d0d0f0f170f090f0f09080b0d0f170f090d0c0d0f170d17171708,
    0x010f0f0d0f0f0f08170c170f0b1f0c080d0d0f0f0d0f171f080d0d0c0f0f]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
