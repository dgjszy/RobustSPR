import SPR.N8.Atlas566.Check28

/-!
# Kernel checks for 935 leaves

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

/-- 21 leaves below this path. -/
theorem tile0165 : Checked
    (route [6, 5, 0, 8, 4, 12, 10, 11, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x17170c1f0d0a0f0f0c0f0b0f0f0c090f0f091f0c171f0f0c080f0a0d0a0c1f170d17170c170e0c0b,
    0x0117]) (n := 45)
  decide +kernel

/-- 58 leaves below this path. -/
theorem tile0189 : Checked
    (route [0, 8, 4, 12, 6, 3, 2, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170c0f0c0b090f170a0f0c0f0f08170c0f0c0b170f0c0f0f0a0f0c0b091f0d0a0d17170a0f0c0c0b,
    0x0f080f0c090a0d170f0f080a0f0f0a0c170f0f0c170f0c1f0f0c0a0d0e170c0b0f0f0a0f0c0f0f0a,
    0x0117170c170f0c0c170f0d170f0c0c0f0f090f0c0c0a0f170f0c170f0c090f0f08170c0f]) (n := 45)
  decide +kernel

/-- 57 leaves below this path. -/
theorem tile0350 : Checked
    (route [13, 5, 1, 11, 9, 12, 4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1f170c170f0c0b17170c170b091f1709170c170a0f0d0a170d0d080e1f17171f080e0a170c1f0b0b,
    0x090d1f170c170b0c0d1f170c1f170c09170d170a0f0d0d17170c0f0f0c0917170c0b17170c170b0c,
    0x010f17081708170f080b170c3f170c171708170a170c0f0d0a170d0d0f0f0c0f0f17]) (n := 45)
  decide +kernel

/-- 31 leaves below this path. -/
theorem tile0410 : Checked
    (route [5, 11, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c08170f08170f09170c1f0f0c080b09170f0c17080a1f17170c091f0a170e0e1f2f09170a0c0d,
    0x01171f090f0a1f170e0d170f0d0c0f0f080f0c0f0f08]) (n := 45)
  decide +kernel

/-- 14 leaves below this path. -/
theorem tile0422 : Checked
    (route [5, 8, 9, 7, 11, 13, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f170d2727170c1f171709170c270b0b090f0f080a0e170c0d170c]) (n := 45)
  decide +kernel

/-- 29 leaves below this path. -/
theorem tile0427 : Checked
    (route [1, 9, 2, 3, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c17170f0f0c0c0e0c0e0f0f0c0f0c0f170c0f0f0f0f0c0c0e0c0e170f0f0f0f0f0c0c0e0e0c0b0b,
    0x010f0f0a1f0b1f091f0c0f0c270f0b1f1f0b]) (n := 45)
  decide +kernel

/-- 54 leaves below this path. -/
theorem tile0531 : Checked
    (route [12, 9, 11, 13, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x17090b0d170c0f0f090f09170c1f170f08170c170f0b090e0f0c0b0f0f0b0f0a0f0d0f0a0d0d0c0b,
    0x1717080a17170f0d0a17170c080c0f170c170a0d17170d0f170f0b0a170d0c090e0b0d17170f0f08,
    0x01171f0c1717170f0f0c080c0d0f170c171f0a17090c1f17170d0c0f]) (n := 45)
  decide +kernel

/-- 69 leaves below this path. -/
theorem tile0538 : Checked
    (route [8, 11, 3, 9, 11, 6, 7, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1f0f090c0d1717090c0a081f17170d0c0f0d0f0f0c170b171f17090d0a17170b1717090a080c0e0d,
    0x1f0c0f0f0f0b17090c0d17170f080f0f08090d0c0a170f1f0c0d170f0a0c17270c0b0f0f0b170c17,
    0x1f0e0d170f170a081f0a1f170e0d0c0d170f0f0b0a0f0b1717170b0d0c170f0b170f0b0c091f0f09,
    0x010f0f0f0f17090c0d081f270a170f0f0b0a]) (n := 45)
  decide +kernel

/-- 60 leaves below this path. -/
theorem tile0561 : Checked
    (route [13, 3, 8, 0, 10, 12, 4, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f08170c0f0c0f0f170c0c171f0f0a0d1f0f0f08170c17170c090e0c08270c0e270d1f0a0f0d0d0b,
    0x170a0f0d0d0e0f0f0f0f0f0c080d0f0c0f0f0f0f0f080c0d081f0c0f0f0f1f0c0d081f0c0a0e0d0f,
    0x0117170c0f0f0c0f0d0a0f0f0f0f17090c080f0f170a08170c0c0d170f1f080c1f0f080f0c0c170d]) (n := 45)
  decide +kernel

/-- 63 leaves below this path. -/
theorem tile0578 : Checked
    (route [3, 0, 11, 8, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0e091717170d170d0d0f171f1708090d170c0d1f0f0f0d170d09170e0f0f0f0d0f0d0d170d0c0e0a,
    0x0d0c270d0d170f0c1f170c1f170c08270b170c0d0d1f1f08170e170b0f0f1708170d0d0f1f0d0d0c,
    0x0c170d0d1f170f0c170f0c08170c0d0d0f1f0c0f0e0f1f0f0d0d0f0f080d0c0e1717170f0f09170a,
    0x010f0f0f170d]) (n := 45)
  decide +kernel

/-- 16 leaves below this path. -/
theorem tile0591 : Checked
    (route [8, 2, 6, 7, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0c170c17170f0c0f0c0d08170f0f0d080c0f1f0f170c170f0c0c0e0e0c]) (n := 45)
  decide +kernel

/-- 44 leaves below this path. -/
theorem tile0691 : Checked
    (route [3, 11, 11, 6, 8, 7, 9, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x090a170f0f0a0f0e17090c170d0d0c0d170f091f1717170b0f0f0b080d0a171717170d0c0a090c0e,
    0x1f0c0d0a170f170d171f0c0d0a090f1f0c0f090f0d1f17170b1717090a1f170a0817170a0f0f0a08,
    0x01270f170d0f1f0a]) (n := 45)
  decide +kernel

/-- 81 leaves below this path. -/
theorem tile0727 : Checked
    (route [10, 0, 8, 9, 4, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x17170b170c1f0f0c090b17171709170c0b0a170f0c0f0f0a17090f0f090a0f0f090f0a0c0b080d09,
    0x170b170c090f0f0c0f0c170f0c090a0d0b080f1717170d170a080d1f0f170b170e2f0c0e0d170f0c,
    0x0c0c170f0c170c0a090d0f0f09170d170f090f0c0d0f170d171f170c0e0d0f0f0f0f0c0e0d1f0c0f,
    0x0f0d0f270d1f0c0d170f0a0f0c0f0f0817170c0e1f170c0a0f0f0f0c170a0e0c0b0f171f0e0b170f,
    0x010f]) (n := 45)
  decide +kernel

/-- 8 leaves below this path. -/
theorem tile0753 : Checked
    (route [4, 0, 13, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x01170f090f0b17171709170a0d0d1f0c]) (n := 45)
  decide +kernel

/-- 14 leaves below this path. -/
theorem tile0840 : Checked
    (route [8, 9, 8, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0f080f0f080f0f080f0f0f0f0f0c0c0e0e0c080f0f080a0908]) (n := 45)
  decide +kernel

/-- 56 leaves below this path. -/
theorem tile0897 : Checked
    (route [5, 10, 4, 1, 3, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x270a0d27271708170b0a0f170c090d371709271f1709081f0f090b1f0e0a1f0f0b1709170e090e08,
    0x0a0f1f0f090a090d1f1709272f081f0b1f0e0a170f170c17090a090e1f0f09170f091f0a1f0d0a27,
    0x012717090f170c170a0f170a090a2f1f090d1f0f092f17090f0f0f0c0a081f0b]) (n := 45)
  decide +kernel

/-- 56 leaves below this path. -/
theorem tile0971 : Checked
    (route [8, 4, 2, 3, 10, 8, 1, 7, 4, 11, 2]) := by
  apply checked (s := stream [
    0x171709170a0d0f0f0a1717170a0b0c0d170f170c0d0a08170f0a1f170a1f170a0e170f0a0d0c0d08,
    0x0e17091717091f0a1f170a170e1f091f0d0e0c0d0f170f0c0d0f0a170f0a0f0a1f1709170a0c0d0f,
    0x011f17170c170a09170f09170a1f170a0c170f09171f0d170f0a090c0e0d0f0f]) (n := 45)
  decide +kernel

/-- 34 leaves below this path. -/
theorem tile1056 : Checked
    (route [13, 11, 10, 5, 7, 13, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f0c0817270f0c080f0d0a170d0d171f170f0a0d0a2708170f080c17271708270b1f090a170c0b09,
    0x010f1717170c0e0d1f09170f0c1f090b1f0c2f170c0827170c170d17]) (n := 45)
  decide +kernel

/-- 34 leaves below this path. -/
theorem tile1148 : Checked
    (route [1, 11, 12, 5, 13, 10, 3, 12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x17170f090f0d0a0b0c080e1f0f0b1f17171708170b170d0a0c0e17170f1f0c0a170b170d0a090b0a,
    0x0147170f0f0b0c0f0f0c08271f0f170f0c0a08170d0c1f171717080c]) (n := 45)
  decide +kernel

/-- 16 leaves below this path. -/
theorem tile1198 : Checked
    (route [4, 8, 6, 2, 7, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x01170f0d2f1717080d0f0c17170a0f0b170c0f17080f0f080c0d270f0c0c0e0e]) (n := 45)
  decide +kernel

/-- 51 leaves below this path. -/
theorem tile1234 : Checked
    (route [4, 2, 8, 11, 0, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x091f1f170e1f0f0e090b0c0f0f1f17090c0b090b37273708270e0a1f1f2f0c2f0b270e0a090b080e,
    0x0b3f1f093f17270d0c27370b090a0d080f2f0b171f08170e0a0f170f090b17371f0e0a0b090f0f0f,
    0x013f1f090f170d27270a0d27172f0a170b0d090a0f1f]) (n := 45)
  decide +kernel

/-- 29 leaves below this path. -/
theorem tile1288 : Checked
    (route [1, 11, 5, 7, 11, 1, 6, 2, 0, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x090d170f091f17090b0c271709371f090b1f17092f1f090b0c0e171717090a1f0c170b27270c0e0b,
    0x010f170f09170c0a1f1717080a170f0f080a]) (n := 45)
  decide +kernel

/-- 40 leaves below this path. -/
theorem tile1315 : Checked
    (route [7, 1, 7, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0c080f0f0c0f0f0f0f0c0f0f0c0c0e0e0c0f1709170f0c0c0f1f0f0f0c0f0f0c0c0e0e0c08090a0e,
    0x010f1f09170c0f0c0f0f081f0f09080f0f080f0f0809090f17090f0a0f0f080f0f170f0f0c0c0e0e]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
