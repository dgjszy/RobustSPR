import SPR.N8.Atlas566.Check12

/-!
# Kernel checks for 939 leaves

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

/-- 19 leaves below this path. -/
theorem tile0033 : Checked
    (route [10, 8, 10, 1, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f170c1f0f0d0c0f0f0a0f0c0c270f0f0a0c0f0d1f0f0c0c0a0f0f0c0f0f0c0a1f0f0c0c09]) (n := 45)
  decide +kernel

/-- 46 leaves below this path. -/
theorem tile0058 : Checked
    (route [7, 4, 12, 11, 3, 6, 8, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0d0f0a0d0f0f0f0d0d0f0d0a1f170a170c0c0f1f0f0d0f0d0f0a0d1f0c0f0f0c0f0d0a170c0b09,
    0x0a0f0a0d1f170b270a170c0c0f0f0c0f0f0c0f0d0f0d0f0a0f0a0d170c0b0f17090f0f0f0c080f0d,
    0x010f170d170f0d0f0d0f0d0f]) (n := 45)
  decide +kernel

/-- 45 leaves below this path. -/
theorem tile0121 : Checked
    (route [1, 9, 5, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170d0b2f170d270b090f0f170d170b0e0f080f0c170b0c170f0d170c170f0c090f0f0c0b090f0d0c,
    0x270b0c17270c09170f0d17090b0c1f170c0d172f0c1f0d09171f0c0f17170c0a0b170d170f0d0827,
    0x01271709170b1f0f0f0d]) (n := 45)
  decide +kernel

/-- 5 leaves below this path. -/
theorem tile0136 : Checked
    (route [5, 7, 11, 13, 3, 8, 5, 10, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f1f0d0f0c170a0f0c]) (n := 45)
  decide +kernel

/-- 3 leaves below this path. -/
theorem tile0209 : Checked
    (route [4, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01170f0c0f0c]) (n := 45)
  decide +kernel

/-- 10 leaves below this path. -/
theorem tile0232 : Checked
    (route [7, 4, 11, 12, 8, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0f0f0f0f0c0d090f0a080f170f0d080d0d]) (n := 45)
  decide +kernel

/-- 20 leaves below this path. -/
theorem tile0364 : Checked
    (route [11, 12, 0, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0117271f0f170c0a171f0a090d0b0f0f09171f0c171f1f17091f080c0b0a0f170c172f0c0a090b0c]) (n := 45)
  decide +kernel

/-- 62 leaves below this path. -/
theorem tile0366 : Checked
    (route [9, 3, 1, 7, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0b0f0c17170c17170b1f0c17170b170c090d1f0c0e0b0c0f27081f0c170d0f0a0f0d0f0d0f0d0d0c,
    0x0e170f0c0f170c0f0f0c08170f0c170f0c080f0f0c0f0f0808090b0e0c0d0b17170c170f0c0c1717,
    0x0c0c17170c0f170c170a0f0d0c170f0c0d1f17170c0d170c0d0d0f170c0f0f170c081f172717090b,
    0x011f171f]) (n := 45)
  decide +kernel

/-- 19 leaves below this path. -/
theorem tile0437 : Checked
    (route [13, 1, 9, 2, 3, 8, 10, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0117170c170c17170a0f0f0a0c0f170f0d0a170c0b170f0c0f0f0a0f0c0b080f0c0b1f0d0f0c]) (n := 45)
  decide +kernel

/-- 66 leaves below this path. -/
theorem tile0619 : Checked
    (route [9, 1, 2, 7, 8, 6, 4, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0b1f0f091f0c1717091f0c0b080d0f1f1f0b170c0d0f170f0a17170c0b0d170f0f0c0c0c0e0c0e0b,
    0x170c1f1f0b1f0c17170c09170f0a170c1f09270c0a1f170c0f0f0c0f0f0c0b090f0f0c170f0c090c,
    0x0d27170c0a1f1f0f0f0c0c0e0c0e17170f09170a0f1709170c0b1f1f0b08170c0d270f0f09170c0b,
    0x011f0f0a0f0c172717091f0c]) (n := 45)
  decide +kernel

/-- 36 leaves below this path. -/
theorem tile0663 : Checked
    (route [1, 10, 2, 3, 1, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0d0d0c0f0f0c0c17170f0c0c17170f0f090a0c17170a0c0b0f1f0a0f170a0c090f0d0f0f0c0c0a0e,
    0x011f0f0f0c0a1f0d0f0c171717170f090a0b0c0f0f0c0f0f0a0f090b1717090f]) (n := 45)
  decide +kernel

/-- 53 leaves below this path. -/
theorem tile0684 : Checked
    (route [3, 6, 1, 7, 9, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x17090d0c0e0c170f170b0f0a0d0f0c1f0f0c1f170c1f0f0c0a0d0f0f0a0f0f0a0f0f0c0c0e0c0e0c,
    0x17170a0d170c0a17170f0b0c0f0f0c170a0f0f0a090a0d17271f0d0a1f0f0b09171f0f090a17170b,
    0x0117170f0d0f0f0f0d0a0f170a0d0c170f1f0a0c090a1f171709]) (n := 45)
  decide +kernel

/-- 57 leaves below this path. -/
theorem tile0685 : Checked
    (route [10, 6, 1, 7, 9, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x1f170f09170d0b0a170f08170f0f090f0d0a0e0f270a0b1f0c270d0c091f17170d0f0f0c0c0e0c0a,
    0x0f0f0c0c0e0c1717170d0b170f0f0d170d0c0a0f0f0f170c08170a0d270d0f170f0c0e0d0c17170b,
    0x011717170b17090a17270f0c0a170f0c090f0f0a1f170c0d17170c090d0c17171f0d]) (n := 45)
  decide +kernel

/-- 71 leaves below this path. -/
theorem tile0726 : Checked
    (route [3, 0, 8, 9, 4, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x091717090c0d0f0f0c170e1f0f0e08170f08170e170b09170f0e17170e09170f0c1f09080c0d0e0a,
    0x0c172717090e0f0c0f0f0f080e0f0c0f0f0b0f0c1f0b090f170a1f09170c080d0d0f0f170c0d1717,
    0x0d0d171f0d0f170d1f0d081f0b1f271708170b0d0c172f0a170b171f0d170b0c090e0f170d1f0d17,
    0x010f170d170d170c27170c2f170c1f170c0827170c09]) (n := 45)
  decide +kernel

/-- 45 leaves below this path. -/
theorem tile0742 : Checked
    (route [5, 5, 13, 4, 9, 0, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0b09081f0f0b170f0b08090f0f0f080e0f1709080f0f0b0f0f090808170f080f170a0f0b0b090a0c,
    0x0817090f0d0e1717090f0a0f0f0b0f0f0908080a1f170b170e170d091f170b0f0f0b090f170b0f0f,
    0x010f0f081709170b1717]) (n := 45)
  decide +kernel

/-- 59 leaves below this path. -/
theorem tile0757 : Checked
    (route [9, 8, 11, 11, 0, 13, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0d170f090f0b1f0f0b080f0f080f0c0f0f080f0c080a1717170f080c0e0f170c0f0b0b090d0e0c0d,
    0x0f0b17092f0f170b0f0f0a090f0b1f17090f0b080e0f170b170d0f0b090a0e1717091f1f1709170c,
    0x010f17090f0f091f09171f090a0d0f170a1f0f0b1717090a0e1f170b0c0d1f17090f0b1f0f09]) (n := 45)
  decide +kernel

/-- 12 leaves below this path. -/
theorem tile0790 : Checked
    (route [4, 6, 7, 2, 4, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x010f17170f0c090d0f0c17170f0c2f170c090d17170c0c0e]) (n := 45)
  decide +kernel

/-- 31 leaves below this path. -/
theorem tile0792 : Checked
    (route [8, 5, 11, 6, 7, 2, 4, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c091f170e171f0e0c0b080f1f09170c0f1709170c080c0f0f1708091f17170c09081f170c0c0a,
    0x011f1f0c1717170c0b0f0f0e0f0f0e0c0b0917170c0f]) (n := 45)
  decide +kernel

/-- 24 leaves below this path. -/
theorem tile0885 : Checked
    (route [3, 2, 8, 3, 4, 1, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0f170d0c0d0f170c0d170b0f170c17170c0d170b080f17170d170b0c0e170f17170d0a0c170b090a,
    0x010f1f0c0f090f17]) (n := 45)
  decide +kernel

/-- 45 leaves below this path. -/
theorem tile1018 : Checked
    (route [10, 7, 5, 4, 8, 11, 2, 6, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f170c1f1f0c0f0f091f1708170e17170f0c17080d090b0f170d0c0d0f0f091f17090c170d0c0b0a,
    0x1f1f17090b0f170d17080c0b0d0f170c1f0d0c0b0f0f0c0f0f0c1f171f0d0c0d0f0f0c1f0d0c0b09,
    0x010f170c0f0f0c0f1f0c]) (n := 45)
  decide +kernel

/-- 48 leaves below this path. -/
theorem tile1094 : Checked
    (route [9, 3, 0, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0c170d271f08170c0d0e271f0d171f0c170d27170c0d0e091f1f081f0b172f0e091f0f09090b0c0d,
    0x091f0b2f1f17090e37370e08171708170917090b0c1f1f1f083f17090e1f0b0c0927170d1f0d1f37,
    0x0117171f0c0d171f0c1f091f0b0c2717]) (n := 45)
  decide +kernel

/-- 62 leaves below this path. -/
theorem tile1190 : Checked
    (route [8, 7, 10, 8, 6, 9, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x27170817170809271f08171708090e1f17080c0b0d0f0f0817170d0b0c0d1f0f0c170f0c0d170c0c,
    0x0f0f081717080c170d0d0b171708270b1f0c0c0e0b0c0f170d27170c0b0f17170c0f0f080a0b170c,
    0x0f170c170d0b0d0c17170f0c0c170f170c0f0f08170c170f0c090b0e170c171717080c0f0f0f0c08,
    0x01271717]) (n := 45)
  decide +kernel

/-- 35 leaves below this path. -/
theorem tile1191 : Checked
    (route [13, 9, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0b17170f090d2708170c170f09170c0b0b0d1f270c171709270f0c1f090b0d09170f0f0d0d0f0c0c,
    0x0117170c27170c170f0c08170f0c1f080b0b17171f170f0817090d0e170c]) (n := 45)
  decide +kernel

/-- 66 leaves below this path. -/
theorem tile1255 : Checked
    (route [6, 8, 2, 0, 4, 8, 9, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0c0d091f0f0c0c170f080f09170f0c0c1f170d17170d081717170d0c0917090f17170c0e0c0a0b0b,
    0x2f0b0f0d0c170f090f0c0d0d1f170c0f0c0f0c0c0e081f2f27080c27170c1f170c080d17270c2f1f,
    0x170c0d1f0f0c0c0e17170c0f0c2717170d0c170f0c0c0e091f170c1f0f0d0c170c0f171f0c0c1f17,
    0x011f1f0c0f0c0f1f0c17170c]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
