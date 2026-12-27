import SPR.N8.Atlas566.Check41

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

/-- 6 leaves below this path. -/
theorem tile0076 : Checked
    (route [7, 8, 4, 12, 11, 10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0f0f0d0d090f0a0f0d]) (n := 45)
  decide +kernel

/-- 57 leaves below this path. -/
theorem tile0128 : Checked
    (route [2, 8, 4, 12, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0e170b0f0c0c0e171f0e170c170b0f0c0b0d1717170f0c170b17081f170c0f0f0c0b090d0e170c08,
    0x0f0a08170f0b170b170c090f0c0f0f0c170b0f0f0c1f0b0917170c170b17170c170b090c170f0f0c,
    0x010f0f090f0b0f0c0f0f0f090f0f0c0f0b0c0d170f0b0c0e170f0f0c170b0e170c0f]) (n := 45)
  decide +kernel

/-- 81 leaves below this path. -/
theorem tile0145 : Checked
    (route [1, 11, 13, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170b170c0c27170f0b17170c0f170c0b0f0d0d0a170f0a0f0c0f0b0c090f170e170c0f090f0c0b0b,
    0x17170c270f0c0b0a0f0f0c0f0b1f09170f0c17090f0d0f0d0f0a0a170d0f0d0d0a170f0d0f0f0d0a,
    0x170c0f0c0f0a0f0d0a170f0f0b170f0a0a0b17170a0c0f0f0a0d090d1f171f0f0d0a170d0d17170c,
    0x0f0a0f0f0c1f1f0c0a17170c090b170f0f0c0a1f090c1717170b0f170b0c0b1f0f0c0c0f170d0d1f,
    0x010f]) (n := 45)
  decide +kernel

/-- 54 leaves below this path. -/
theorem tile0149 : Checked
    (route [5, 9, 7, 8, 11, 13, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0b170f0c0f0c0f0d091f1709170d270f0c0c270d1f17091717090a1f170a0c170d0f0d0f0d0a0b09,
    0x170a0f0d0a171f170f090f0a0a0e0f0c170b0c0b1f0f0d0d0f1f0d0d0f170f0c0f0d170f0c0f0d0a,
    0x011717170a0f170a0c0f170a0f0c0c0b1f1f0c17170c0917170c2f09]) (n := 45)
  decide +kernel

/-- 65 leaves below this path. -/
theorem tile0164 : Checked
    (route [7, 1, 4, 12, 10, 11, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c081f170c090c0e0f0d0a1f0f090f0f170a08170c0f0d0a1f0f0d170c0b1717170c0a170d0e0b0d,
    0x0d0f0a0d0f0f0f080f0a0d0f0c0f0f0f080f0b0f0a0d170f0b170c0c0e080f0f170f0d0d080f170f,
    0x0b1709170f0f0f08170c0e0a1717170c0e090c0f0f17170c0a17090a0b171f0f09170b0c0e0f1717,
    0x010f0f1f0f0b080d170f]) (n := 45)
  decide +kernel

/-- 26 leaves below this path. -/
theorem tile0185 : Checked
    (route [10, 1, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0c0f0f0c0f0f0c0c170d17170c0f0d091f17090a0d0f0f0a170f090f0c0f0f090f0c0a0e0f0c0c,
    0x011f0f170a0c0f170a0f170a]) (n := 45)
  decide +kernel

/-- 28 leaves below this path. -/
theorem tile0193 : Checked
    (route [6, 5, 3, 8, 4, 11, 12, 6, 3, 2, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x17171717080c0b17170f17080c0b090f0f1f0a0c171f0c1f0d0b0f0f0f080c17170c1f0d0b090a0c,
    0x01170f090f170f090c170f0f090a090a]) (n := 45)
  decide +kernel

/-- 7 leaves below this path. -/
theorem tile0298 : Checked
    (route [3, 5, 13, 0, 2, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01171717081f09170b170c0e0f0c]) (n := 45)
  decide +kernel

/-- 42 leaves below this path. -/
theorem tile0369 : Checked
    (route [3, 4, 12, 4, 3, 8, 7, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x081f090d1f0c1f170c0b1f170c0e1f170e0c17170c170e1f170c091f0c171f080f0c0f0a0d0a0d0e,
    0x0817170f08170c0e1f0b0d171f17080d0a0e170c0f0f0f0f0f0c170f0c0a0d081f170e0c0d170f0f,
    0x01170f0f]) (n := 45)
  decide +kernel

/-- 12 leaves below this path. -/
theorem tile0376 : Checked
    (route [10, 8, 7, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f0f0a270c1f17170f0f080c0c171f0c0f0a0f0d0d0b0c]) (n := 45)
  decide +kernel

/-- 64 leaves below this path. -/
theorem tile0379 : Checked
    (route [10, 5, 4, 6, 12, 4, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f081f0f0f080c17170c090b0a0f0f080f0f0c0f0f08080b0f0f081708170f080f0f0c0e0b0a0c09,
    0x0f08081f170c170f0c080b170f0c0f0f08081f1708091f1f080f0f0c0e0b0a0c0f0f0f0c1f090b17,
    0x0c171f0c090b170f0f080c0f0f0c090f1717080d0f0f080f0e0c0f1708170f080c090b0a170f0c0f,
    0x01170f081f0f0f08]) (n := 45)
  decide +kernel

/-- 73 leaves below this path. -/
theorem tile0474 : Checked
    (route [1, 11, 6, 7, 2, 3, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170a0f0d0f0b170c170f090a0d170f09170b0f0f0b0c170f09170c0a0d171717170c0d0a170b0b0c,
    0x17270d1f0d0c0e091f0f270a0c2709170b0b1f171f0917170f17090f0a0d080e1717090b270c0d17,
    0x0f0d170d0a1f1f0d270d0c0e0f0f0f0f090f0b080d0f0f170a0c0f0b17170c0a0d1f1f0c0d170f0d,
    0x010f0f0f170a080d0f1f0c1f0a0d171f0c0f170a170c0a0d1f0f]) (n := 45)
  decide +kernel

/-- 5 leaves below this path. -/
theorem tile0528 : Checked
    (route [4, 13, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0a170b0f0c0f0d]) (n := 45)
  decide +kernel

/-- 44 leaves below this path. -/
theorem tile0536 : Checked
    (route [8, 4, 3, 9, 11, 6, 7, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0d2717170c170e0e2f0c0f0f0b170c0f0f0a0f0c090f170b170c081f17091f0c1f0f0c080a0d0d,
    0x170f0b1f0a0f0a0d2f0f0f0c27170c170a0d0e0c080d1f170c170f0b0f0f0a0c0817170c0a27170c,
    0x01170f0f1f0c0d17]) (n := 45)
  decide +kernel

/-- 66 leaves below this path. -/
theorem tile0654 : Checked
    (route [9, 8, 7, 13, 11, 6, 8, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f0c27170f170c0a0c0d0a08170f170c1f1717170e0a0c0d0a090b171f1f17092708170b0c0a0b,
    0x0f0f0c0d170f0d171f0a0f0f0a080c0d0a09171f0f170a171f0a0c0d0a170f17170f090a0a0c0e17,
    0x0d0a0f0f0f080d170f170f170c0d0d0a0c0e0f1f0c0f170d0f0f0f0c0a170f170a0e0c0d0a082717,
    0x010f1f0c1717170a1f17090c]) (n := 45)
  decide +kernel

/-- 73 leaves below this path. -/
theorem tile0777 : Checked
    (route [11, 11, 9, 1, 6, 7, 8, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x17170e0c1f0f0c0c0a0f0f17090f0a0c17170f1708090d0f1717170e090d0c17170c0a0c0e0d0809,
    0x0d0f170f0c0d17170f090c0f0b171717090c0e170f0c0f0f08170c170f0c1f170c08090d0c0f0f0d,
    0x0d0c0f0f0c0f0f0f090f0a0c0f0f1f080c0e17171f170c090d0f17080f17080c0e0f170f0e090a0c,
    0x010f0f0f080f17170e0c080d0f17170e0f17080f0f0c0e170a08]) (n := 45)
  decide +kernel

/-- 18 leaves below this path. -/
theorem tile0793 : Checked
    (route [12, 11, 6, 7, 2, 4, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x011f170e17170e0c171717170e170c0d0b1f271f0e170f170c0e0c0d0b09171709170c0c]) (n := 45)
  decide +kernel

/-- 75 leaves below this path. -/
theorem tile0824 : Checked
    (route [6, 4, 9, 0, 6, 8, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c0f1f0b090f17090f0c0a171f0b17090f0f090f0c0a080c090d1f0f171f09170c0d0f0f0c0c0e0c,
    0x0f0e17170e0c090a17170c171f0c0b170f0f0c0b0917170c0f0f0c09170f0e17170e0c0b0a081f0f,
    0x0f0c0c170f0e0f170e0c170f0c0a1717080f0c0c08170f0e17170e0c170f0c17170c0b0917170c17,
    0x0117170c0f17170c0d170f0b170c0809171f090c0f0f0e170c0f0f0c0a17]) (n := 45)
  decide +kernel

/-- 37 leaves below this path. -/
theorem tile0968 : Checked
    (route [11, 2, 3, 8, 1, 7, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0f1f090f0a170f0f090d0f0b170a08270f0b170f0d0f0d0a170f0d0b090f0f0a1709170a170b0d08,
    0x0117170c0f170a0f0b170a080f0f090f0e0d0f170a27091f0d170b171f090f0d0a09]) (n := 45)
  decide +kernel

/-- 33 leaves below this path. -/
theorem tile0991 : Checked
    (route [1, 7, 8, 10, 3, 1, 9]) := by
  apply checked (s := stream [
    0x170c0f170f0f0c0c0e0c0e0b170f0c0f0c0f1f0c0f0f0c0c0e1f0f0c1f0f0f0f0f0c0c0e0c0e0b08,
    0x010f170a0f0c170f170a0c0f170f0f0c0c0e0c0e17170c0f0c0f]) (n := 45)
  decide +kernel

/-- 10 leaves below this path. -/
theorem tile1033 : Checked
    (route [4, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x01171f270b0e170c170f081709170c091f0b0f0c]) (n := 45)
  decide +kernel

/-- 40 leaves below this path. -/
theorem tile1157 : Checked
    (route [5, 0, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x081f0b091f17090c0b0f0f0b1f08170c1f170f08170b170c0b090a0d1f170c170f170b170c0e0d0c,
    0x010f170d1f170f090d2f0c0b27170c0b170f0f0917080f0c0f0f090f08090b1f1709170b27081f17]) (n := 45)
  decide +kernel

/-- 34 leaves below this path. -/
theorem tile1194 : Checked
    (route [0, 13, 5, 11, 1, 6, 2, 7, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170c2f0b0b1717170c0b090f0f080f081f1709170b1f0c0b0f2f1f090b090a0d1f1f1f09170c0d0c,
    0x010f1f0f0c0d0f170b090f270d17090b0f0f09170b0c0f0f0817092f]) (n := 45)
  decide +kernel

/-- 35 leaves below this path. -/
theorem tile1263 : Checked
    (route [3, 1, 0, 1, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x17090c0e0c170f0c171f170c0d17170f0f0c0c0e0c0e0c0e2717170f17170f0f0c0c0e0e0c0e0c0b,
    0x010f270a2717170f080c0e0d170c0f1f0c0f09170b17170f080d1f09271f]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
