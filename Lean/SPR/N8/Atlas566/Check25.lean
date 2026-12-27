import SPR.N8.Atlas566.Check18

/-!
# Kernel checks for 969 leaves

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

/-- 63 leaves below this path. -/
theorem tile0001 : Checked
    (route [1, 0, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0f09170b0f0f0c0c1f0f0b0f0f090f0b0a0f0c0f0f0a090f0f0a0b1709170d0f0c0f0b0f0c0a0b,
    0x0c0b1f0f0c090f0d0a0f0f0a0c0b0f0f0c0f0f0c170f0c0a0f0c0b090f0f0f0c0f0b0a0f0b0f090f,
    0x0c0a170f0a0c1f170c170f0d0f0f0c0f0d0a0f0f0a0c0b0f170a170c09170f0c170f0c1f0f0a0a0f,
    0x010f0f0c0f0f]) (n := 45)
  decide +kernel

/-- 61 leaves below this path. -/
theorem tile0025 : Checked
    (route [1, 9, 13, 8, 0, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170f0b0a0f0c080f0f0b0f0c170f0d17090f0c0a0f170a0f0b0f0c0b09170b0f0c0f0c0b1f0f0d0d,
    0x0c170f0b0a170f0b091f0f090b0d0e170c0f0f091f0f0b170f0b0f0b0f0a0f0d0d0e170c0a170f0b,
    0x0f170a1f0c170f0c17090f0f0c0f0d17090a0f0c0b1f17170a0f0c0b090b170c170f0b170f0b0f0f,
    0x0127]) (n := 45)
  decide +kernel

/-- 12 leaves below this path. -/
theorem tile0108 : Checked
    (route [10, 12, 4, 8, 7, 11, 13, 8, 10, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f090f170c0f0f0c0f091f0f0c0c0a1f0f0f0a0c090b]) (n := 45)
  decide +kernel

/-- 16 leaves below this path. -/
theorem tile0141 : Checked
    (route [10, 8, 5, 10, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01170f0c0f0f0c17270f090c0c170f0c0d0f0f0c1f0c080b0f0f0a0f0c0f0d0c]) (n := 45)
  decide +kernel

/-- 29 leaves below this path. -/
theorem tile0201 : Checked
    (route [13, 5, 3, 9, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f090a170c0d170f0c0f0d0f0a0f0a0f0d0f0d0c0f170c170f0c0c170d0f170a0f0c0d1f170d0a08,
    0x0127270f0d0c1f0a170f0b0d0f0f0b170917]) (n := 45)
  decide +kernel

/-- 73 leaves below this path. -/
theorem tile0212 : Checked
    (route [0, 10, 12, 4, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1f0b17170c170b170e17170c0f0d0a1f0b0917170c170e1f170c170e09170b0c0d270f0c0f0b0c0e,
    0x0d0a2f0b0e0d170c0f170f1f170c170e0d170b0817170c170e0f0b0c0d1f170c170e0f0f0c0f0d0a,
    0x0b1f170c170b0f17170c170b0e08170c17171709170c0e1f0b170c091717081717170c0e09170c0f,
    0x010f170f170f0908170c0f1708170c0a0e170b0d17170a0f0c0f]) (n := 45)
  decide +kernel

/-- 17 leaves below this path. -/
theorem tile0305 : Checked
    (route [5, 11, 5, 10, 13, 7, 2, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01170f1f0f0c0e0f0c08170a1f0f0c1f0f0c170f0c0f0b09170a08091f0d170a0f0d]) (n := 45)
  decide +kernel

/-- 41 leaves below this path. -/
theorem tile0310 : Checked
    (route [1, 7, 9, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1f170c0a171f1f0c0c0e0f1f0f0f170c0a0f0b0e0a0b090d2f0f090f0b0b1727170e0e170c170b0c,
    0x17170f0f0f0c0f0b0a080d0d1f0f1717080a170f080c0e171f170c0a0b1f271f0c270f0b0b0c0e0f,
    0x010f]) (n := 45)
  decide +kernel

/-- 5 leaves below this path. -/
theorem tile0354 : Checked
    (route [12, 8, 11, 9, 12, 4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0f0f0f0c0d080d]) (n := 45)
  decide +kernel

/-- 8 leaves below this path. -/
theorem tile0373 : Checked
    (route [12, 3, 11, 12, 4, 3, 8, 7, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01170f0f170f0f0f0f0a09080c0d0d08]) (n := 45)
  decide +kernel

/-- 30 leaves below this path. -/
theorem tile0400 : Checked
    (route [12, 13, 4, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0a0d080f0f08170c0f0f0f0808170c0a090f0f1717090d08170c0f0f1717090d08170c0a0b0e0d,
    0x010f0f1708170c0f17080f0c0b0f0f0f0f0c1f0f]) (n := 45)
  decide +kernel

/-- 64 leaves below this path. -/
theorem tile0600 : Checked
    (route [1, 7, 10, 11, 1, 11, 9, 6, 7, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0a0d0f170d170f0f0c170d0d0c0f170d171f170c170f0c090d0d0f0f0d0f1f170c0d0d0a0c0e0b,
    0x0b091f0f0f0f080b170c0f0f0a0f0c090d0c17170e170c0f0f08170f080c0f1f0c090d170f081709,
    0x0e0b1f0f0f080f0c170a0d0c0f17170f0c0d0d17170c1f17170b0f170b080c0d171f0e1717170c0a,
    0x010f0f0f0817170a]) (n := 45)
  decide +kernel

/-- 60 leaves below this path. -/
theorem tile0610 : Checked
    (route [4, 6, 1, 10, 3, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x090f0f090a0d170f0a170f0a0f17170c0f0a0d0c0e0c0c0e1f17170f0c0e0d17170f170c0c0e0c08,
    0x0c1f1f0c17170c0c17170c0f170c0b090f0f090f0c0f0f0c0f0b1f0c090f0f090a0a0d171f0f0f0b,
    0x010f1f0d0f0c170f0c1f09170b170f0c0c0f0f090f0f090f0c090f0c0a0d1f0f0f0927090d0f0f09]) (n := 45)
  decide +kernel

/-- 22 leaves below this path. -/
theorem tile0821 : Checked
    (route [4, 2, 0, 6, 8, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x1717081f1f170c1f0a0f0f0e1f0c0f0f0c0a080d0917170f0f08170c090d0c0f1f0f0f0c0c0e0c0e,
    0x01171708]) (n := 45)
  decide +kernel

/-- 47 leaves below this path. -/
theorem tile0864 : Checked
    (route [7, 9, 1, 4, 7, 8, 2, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0d0f170c0d090b1f0f0d0f0f0d170f0d0d0c170f0f0d170d0c170b090f0f0d0f0f0f090c0d0a0b09,
    0x0f0f0d090f0f0c170f0d09081717080a0d0c0f170d17090f170d0f0f0f0d0c0d0f0f0f080d0a0f1f,
    0x010f170d170f090d0f170d0f0f08]) (n := 45)
  decide +kernel

/-- 56 leaves below this path. -/
theorem tile0871 : Checked
    (route [8, 9, 5, 4, 0, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x09270e0d17170c1f0d0c0a170f0c170c272f0b1f0b370c1f1f0c09170f090f0c1f08170c0a0d080b,
    0x0b1f0c170a27080d0c0b1f6f0c27092f1f1708170a2f170a090d0c170f09170c1f170c17170c270a,
    0x010f0f080f0f08170f171717080a0d0c0f0f0f0f090c0a090b0f0f0c0f271f09]) (n := 45)
  decide +kernel

/-- 64 leaves below this path. -/
theorem tile0883 : Checked
    (route [11, 7, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0c0b17171f170b0c0d17091f0f09170f0f0a1f0c1f1f0c081f0e1f0f170c0d0f0d090d0c0a0b0a09,
    0x170a27091f0a17170f0a091717170a09081f0a170e0c0b0a0d0c170f090f0f0f170f0f0917090b0d,
    0x0f090f0f081f0c0a0c0a0b0d0f1f0a0f171f17370c0b0a27090b0f0f0f090f0f0a0f170a090c0b0f,
    0x01170f0f0817170f]) (n := 45)
  decide +kernel

/-- 60 leaves below this path. -/
theorem tile0926 : Checked
    (route [5, 13, 9, 1, 4, 0, 4, 8, 7, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0f0d0d0c0917170d171f0c170d0d170f091f0d091f270d1f270e0f0f0e0d170f0b0f0d090d0c080a,
    0x0b0d08171708170b171708170d170b0d090c1717170e0d1717170e1f0d0d0c271f0d171f0d1f170b,
    0x010f1f0b170b17170f0b0b1f0b081f170b0927170f090f0b1f170b0e0d1f0f0b17170f090b1f0d27]) (n := 45)
  decide +kernel

/-- 40 leaves below this path. -/
theorem tile0941 : Checked
    (route [11, 10, 3, 1, 0, 8, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0f0a0b08170f170a0f0a0d0f0f0d0f170d170f0a090c08170d171f0d0f0f0d0f0f090a080f0d0b09,
    0x01170f090f171f0c0d0f0f0a0d0a1f170d0a0f0f0d1f090f0f0d0f0d0f170d0f0d090c1f170f0d0c]) (n := 45)
  decide +kernel

/-- 38 leaves below this path. -/
theorem tile0957 : Checked
    (route [11, 10, 1, 7, 8, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0d0a0a09171f0d0f0f0c170d0f1f0d1f0d080c17170c0a0f0f1f170a0b0d1f0d0f170d0f0d0a090a,
    0x011f170f170d0a0f0f09170f0f090a170d0d170f0917170f0b0a170d0d080b0a0f170f0f]) (n := 45)
  decide +kernel

/-- 51 leaves below this path. -/
theorem tile1096 : Checked
    (route [11, 5, 3, 10, 0, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x080a0b0f0f090f170c0a171717080e1f0f080a17170c171708170e1709170f091f080a0d0e0b090c,
    0x170f080e0c170f0f0c17080d0a371f083717270d08170e0e170f0c170f0c0f0e0e1717170e170c0d,
    0x01170f092f1f371f0f0e0e0c0a3f170f090e090b0f17]) (n := 45)
  decide +kernel

/-- 45 leaves below this path. -/
theorem tile1175 : Checked
    (route [1, 11, 13, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170b0f0c0b0b0f0f09170c1717090f1f0b170f0a090e0d0f170d0c1f170f0a0f0f09090d1f0c080d,
    0x0c0c170f0f0c17090a0f17170c0a170d1f170d0817170f0b170d0a090d1f0c0f170f0c0f0b0a1709,
    0x01171708170917170817]) (n := 45)
  decide +kernel

/-- 3 leaves below this path. -/
theorem tile1260 : Checked
    (route [13, 8, 2, 7, 4, 8, 9, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x011f1708170c]) (n := 45)
  decide +kernel

/-- 64 leaves below this path. -/
theorem tile1280 : Checked
    (route [11, 6, 0, 2, 8, 7, 1, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0a1717270c0a09172f1f090a1717170c0e1f170c1717091f17090c0e0d0c081f3f171f0c0e0c0b09,
    0x0d0c0e171f17090a0f171709170c0d17170c271f09170f0e170f0e090c0d0e0a080c17170f170e0c,
    0x1f0c0f270a17170f090a0c080d0a171f17090a27171f17090a080c0e0f0f08170c1717090f171f09,
    0x01270f17170c0d1f]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
