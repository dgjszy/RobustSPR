import SPR.N8.Atlas566.Check49

/-!
# Kernel checks for 942 leaves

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
theorem tile0029 : Checked
    (route [1, 10, 1, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0a1f0c17170c0f170a170c17090b1f0c0f0f0c1f1f0f0c0b0f09170c0b0f0d0f0c0a0b]) (n := 45)
  decide +kernel

/-- 5 leaves below this path. -/
theorem tile0043 : Checked
    (route [3, 0, 8, 11, 12, 11, 6, 3, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0127170c170b0f0b0f0c]) (n := 45)
  decide +kernel

/-- 83 leaves below this path. -/
theorem tile0044 : Checked
    (route [10, 0, 8, 11, 12, 11, 6, 3, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d1f0b0f0f0f170f0f170c0f0b09080d080d0f0f0c17170c09170b27170e0f0b0c170d0f0a0d0e0c,
    0x0d170a0d0f0f0f170f170f0c080e0d0d08170f170f0b08170c0e0f1f1708170b0e170c09170d0f0a,
    0x0c0a0b08090f0f0f0c090f0f080f09170c080b271f090f0f0f0c080f0b0f0f0c1f0b170b090c0e17,
    0x170a170b0809080d171f0f0f090f170c080f0a0d080f0f0f090f0a0d170f0b0f0f0c0f0d0a17170f,
    0x010f0f170f0f]) (n := 45)
  decide +kernel

/-- 1 leaves below this path. -/
theorem tile0114 : Checked
    (route [4, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f]) (n := 45)
  decide +kernel

/-- 5 leaves below this path. -/
theorem tile0282 : Checked
    (route [10, 4, 11, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01171f2f0a0f1f0a090b]) (n := 45)
  decide +kernel

/-- 29 leaves below this path. -/
theorem tile0345 : Checked
    (route [6, 12, 5, 11, 10, 2, 12, 4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0b170e171708170b170e0c17170c170e0b0927170c0f0f0c0e1f0b1f170b170c0f0f0c0e1f0b090c,
    0x010f1f0f0b08170f0f0c0f0b080c0f0f0917]) (n := 45)
  decide +kernel

/-- 32 leaves below this path. -/
theorem tile0396 : Checked
    (route [12, 6, 4, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x080b090d080f0f0f0f1f270a0d080f27080b0d080f0f0f0808170f170b080a17170a170e0b090c0d,
    0x010f0f0f0f0f170a0d0f0f170c08170f0f0f0c17170c0a0d]) (n := 45)
  decide +kernel

/-- 79 leaves below this path. -/
theorem tile0415 : Checked
    (route [2, 0, 11, 13, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c1f0f0b080d27170c17170f0c0b170c090f0f080f0c0f0b0f0c0b170d0d0a170c0b1f0f0d0d09,
    0x1717091717090c0a0b0f170a0f0c0c17170c17270a0f0f090f0b0c170f0c082f1f0f0b0c090d0f0f,
    0x080a090e0b170f0f090c1f170c0b0f0d0a0d0f0f090f0c17170a17080f0c0b0f0b0c1f0d17171f0c,
    0x010f17170a081f0f0f0c090f0f090f0c170f0f0f080c0f0d0d170f0c081f170c0f0f0d1f0c1f]) (n := 45)
  decide +kernel

/-- 24 leaves below this path. -/
theorem tile0420 : Checked
    (route [5, 1, 9, 7, 11, 13, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0a170c0d170f0d0c0f171f170b0e0f0c0b1f170a170c091f1f0f080f0f09090e0f0c0a0d0f0f0d0c,
    0x01170f090f0a1f17]) (n := 45)
  decide +kernel

/-- 62 leaves below this path. -/
theorem tile0476 : Checked
    (route [11, 8, 11, 6, 7, 2, 3, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d170f0e0f0f0a170e170b0917170e0c0d0f0f0d0f0f0c0d1f0f0f080f170c090d0f170e0c0d080a,
    0x0f090c080d0d17170d0f0f0d170d08170f0f0d170d0c090f1709270d171709170f09080d0c0e0f17,
    0x170d080d1f0f090f0f0d0c170b0d1717170c0a0f0b17091f0c0f170c1f091717090c0f170c17090f,
    0x010f0f17]) (n := 45)
  decide +kernel

/-- 62 leaves below this path. -/
theorem tile0506 : Checked
    (route [10, 6, 7, 1, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f0c0d0a17170c17171f0c0f0f09170c0c0b0c0f0f0a0f0c0d09270f0c0f0c0f0d0f0f090c0c0a,
    0x0c270f0f0c0f0d0c1f0f0d170f0c0f0d0c0a1f0f0c0c0b091f0f0f0c270c0d0f0f080f0c0d0f1f0d,
    0x170f0d0c1f171f0c0a0f0f0c0f0f08170c0c0f0f0c0d0c0b0f0f080f0c0f0d0f0c0c1f1f0c0f0f0c,
    0x010f0f0c]) (n := 45)
  decide +kernel

/-- 16 leaves below this path. -/
theorem tile0618 : Checked
    (route [2, 1, 2, 7, 8, 6, 4, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x01370f0c170f0c170a171f0f1f0b090d0f0f0b0c0f0f0c0a0b1f0f0f0c0c0c0e]) (n := 45)
  decide +kernel

/-- 62 leaves below this path. -/
theorem tile0647 : Checked
    (route [12, 13, 7, 4, 6, 8, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0a270f0c0d0f0f0a0a0a2f1f0a0f17090f0c1f1f0a1f091f27090b0f17090a2f1f0a0c0e0d0b09,
    0x0f0a0d1f17170c170b1f0a0e0917171709170a0e081f0a1f0f0a0c0e0d0a1f271f17090d170c0a17,
    0x090a1f270f0c1f090e0d0f170c170f17170c0a17090e170c0a0b1717170c0e0b27170f0c0f17170c,
    0x01171717]) (n := 45)
  decide +kernel

/-- 60 leaves below this path. -/
theorem tile0832 : Checked
    (route [4, 9, 7, 6, 8, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170f0c0a170f170b090f0f080c0f0f080f0c0a080d0c090f0f080f171f0f0c090d0f0f0c0c0e0c0e,
    0x0c0c0d0a170f0c0f0f081f0c1f1f0c0f170c0b09170f0e17170e0c0a0d080f0f0c170f0f0809170c,
    0x010f17170f0f08080f0c090d0f0c0f0f0c17170c081f170c0c0f0f0c1f0f0f0e0c09170f0f0e0f0f]) (n := 45)
  decide +kernel

/-- 33 leaves below this path. -/
theorem tile0890 : Checked
    (route [2, 3, 0, 1, 2, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0e0d0f1f0f1f0d171f0c1f171f0a0c09080d171727080d0f1f0f090a170b270e090b0d1f170d0d0c,
    0x010f17171709170f1709080c0d0d1f0f0d1f170c0d171f0d170e]) (n := 45)
  decide +kernel

/-- 33 leaves below this path. -/
theorem tile1003 : Checked
    (route [9, 3, 5, 6, 4, 2, 6, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f0d0f0d0d170b170c170f0c0f170d170c0a170c0917080c270d170c2f170f0c0c2f09170d170c09,
    0x011f17170d1708170f090b0c17270c171f0c0909170f0c27170a]) (n := 45)
  decide +kernel

/-- 20 leaves below this path. -/
theorem tile1009 : Checked
    (route [3, 8, 11, 3, 12, 5, 13, 4, 2, 6, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0127170d1f091f1f170d170f0c0c1f080e17170e1709170c0b1f170c1708170f0c0b09170d0a170c]) (n := 45)
  decide +kernel

/-- 47 leaves below this path. -/
theorem tile1016 : Checked
    (route [2, 3, 7, 5, 4, 8, 11, 2, 6, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0b0b0c170d0c171f0c1f271f080d1f0c0d1f1f170c0d171f0c090b3f272f0e1f170d0b0c170d0c09,
    0x170c0b27170e170c080d171f0f0d0d17170d0b170f0d170f0d0b1f0817170d270b0e27170d17170d,
    0x011717170d0d3f0c27170e170c17]) (n := 45)
  decide +kernel

/-- 14 leaves below this path. -/
theorem tile1121 : Checked
    (route [9, 7, 8, 9, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x01171737170c0e0c170f0f0c1f170f0c0c0a0e0917170c0f0f0c0909]) (n := 45)
  decide +kernel

/-- 39 leaves below this path. -/
theorem tile1139 : Checked
    (route [7, 8, 9, 1, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f0f0c0c170f0c170b0f0f0c0c09172f170c0e1f170b091f0c0f170b1f090d0f171f0c0e0c0a0e0c,
    0x011f1f0f170f0d0d1f370d0b0a0e1f270b0917172f0e170b1f090a0b17270d0f0c1f170d170c]) (n := 45)
  decide +kernel

/-- 70 leaves below this path. -/
theorem tile1201 : Checked
    (route [1, 7, 11, 8, 6, 2, 7, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x171708170f0c0e0f0f0f08090f0f080f0c0e080d0f170f17080e0d0c0d0f0f0d0f0d1f0f0c0d0c0a,
    0x0f0d170f0f09170b0f170b080d0d0c0e0f0f0f0c0d1f0d0f17170f080b0d170f0b0c0d0c171f0d1f,
    0x0b17170b0908171f0f0f080b0d0c0d0d0f0f0d0f0f0c170f0c0f170b091f170b0f170b09080d0d0f,
    0x011f0f0f0c0d270f0c1f170c1f170b090f170b17]) (n := 45)
  decide +kernel

/-- 60 leaves below this path. -/
theorem tile1206 : Checked
    (route [8, 11, 1, 6, 9, 7, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x1f080d0a0d1f0f091f270d0c0e270f17081f0d0e1f0c0f1717080a0d0c1f0f091f27170c0e0c0b0b,
    0x0b1f170c0c0e0c17170c0f170e170c0f170f090a1f0c0b0d171f0d0c0d080f17270c0a1717170f09,
    0x01171f0c17170d270c0c17170c1717170f090e0a17170b0c0d1f170c0c0d171f0c170f0c1717170c]) (n := 45)
  decide +kernel

/-- 43 leaves below this path. -/
theorem tile1213 : Checked
    (route [9, 7, 11, 8, 6, 9, 7, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f0c270b0f0b0d0c0f0f0c171f17091f0c0d0d171737170b0d0a17090b0f17170c0d170d2f0d0c09,
    0x0e170c170b1f1f0f090e1717090c0f270b170c17170c092f170c1f170c090b080d0d0f1f0d170d17,
    0x01171f0d0f17]) (n := 45)
  decide +kernel

/-- 44 leaves below this path. -/
theorem tile1304 : Checked
    (route [4, 5, 11, 6, 2, 1, 7, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0f0f0c170c0a0e0f1717090e170c1f1f0c17170c091f1f090f0f0c0e170f0c0f0f0c0e0c0a0e0908,
    0x0c0e170f0c170f091717090c0e17170817170c170e1f170e0c0e0a09171708170f0c170e17170e0c,
    0x01170f170c0f0f08]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
