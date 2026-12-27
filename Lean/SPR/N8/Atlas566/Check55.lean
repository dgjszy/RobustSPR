import SPR.N8.Atlas566.Check48

/-!
# Kernel checks for 912 leaves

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

/-- 15 leaves below this path. -/
theorem tile0132 : Checked
    (route [4, 6, 3, 8, 5, 10, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0a0f081f09170c1f0f08170e17170a09170c0b170c0f0d17080f0c]) (n := 45)
  decide +kernel

/-- 62 leaves below this path. -/
theorem tile0168 : Checked
    (route [7, 8, 4, 12, 10, 11, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x080f0d0a0b170f170c0f0d0a17170c0f0f0c090f17170c080f0d0a0c0f0f090f0d1f170e0c0b0e0d,
    0x170b090c080f170c0f0f0c0f170c0f0d0f0a0d080f0d0a171f0f09170c170b0a1f0f0f0f0d0d170c,
    0x0f0f09170f09170b0f0f0a0a170d0d0f1f0f0b17090a1f0f090b170f0f08170c0e1f0b0f170f0c0a,
    0x010f1f0d]) (n := 45)
  decide +kernel

/-- 28 leaves below this path. -/
theorem tile0315 : Checked
    (route [1, 0, 13, 5, 4, 12, 10, 11, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0d0c081717170b0c17170c08091f1f17080c0f0f170f080c0a090f170f080f0b0a17090b0b0e0a,
    0x01271f17091f0b1f17170f0d0a0c1717]) (n := 45)
  decide +kernel

/-- 26 leaves below this path. -/
theorem tile0330 : Checked
    (route [1, 6, 5, 13, 12, 9, 4, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x091f17090b1727170c0e170b0c0d1f0f0c170f0c091f0f0c0b08170f081709170c170f0c0b0b1f0c,
    0x011f1f0c170f0c0b17170c1f]) (n := 45)
  decide +kernel

/-- 55 leaves below this path. -/
theorem tile0346 : Checked
    (route [13, 12, 5, 11, 10, 2, 12, 4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0a0d171708170c0f0f080f0d0a171708170c17170c0b091f170c0c08171708170b170c170c0b0e09,
    0x0a0d1f170c0c080f0f1f0f0a0d08170c0b0e0f0f0f0d0d1f0f0c08170c1f0b0f0f0c0f170c170d0f,
    0x010f0f0c0f0f0f0f0d0d170c0e08170c270b0f170f0d0d1f0f1f0c170d0f]) (n := 45)
  decide +kernel

/-- 21 leaves below this path. -/
theorem tile0382 : Checked
    (route [11, 5, 11, 6, 12, 4, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0917171f090a0f170b170f170817170b090d0a0c0b17170f091f0f090f1f0b0f1708090c0a0b09,
    0x0117]) (n := 45)
  decide +kernel

/-- 68 leaves below this path. -/
theorem tile0630 : Checked
    (route [7, 8, 2, 6, 3, 1, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0a0f0f091f0f0e0f0a271f0a090c0e0f0f0c1f091f0a1f0f0a170f0c17091f0c1f0f0c0a0e0b0c0a,
    0x09170f0a0c17170f0a0a170917170b270a27090c0b0e0d0c171f0f0c0b0f0f0c1f0a090f170f090b,
    0x0f1f170b0a0e0c0d17170c170f170c17091f0c0e0a1f0f09170f091f0f090f0f0a0c0e0b0f0f0a17,
    0x011f170e172717090a0c1f1f0f170a0b]) (n := 45)
  decide +kernel

/-- 38 leaves below this path. -/
theorem tile0707 : Checked
    (route [0, 9, 3, 1, 6, 10, 1, 2, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c0d0a0927171f170c0e0d0f0f0c0a0f0f0d170f0c0d270a090c0f0f090f170b170a170f0c0c0e0c,
    0x010f170d1f170c0f0f081f0e0f170e0c0b1f170c0a0d0f170d0f17170e0b270c0d0f1f17]) (n := 45)
  decide +kernel

/-- 54 leaves below this path. -/
theorem tile0716 : Checked
    (route [0, 8, 9, 4, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0a0b0d170c0d0f0f0c0c09170f0c0f0f0c1708170c2f170c0917170c0b0d0f170f0f0c0c0e0c0b0e,
    0x0a0b17170a090f0f0a0c0f0f0f09170a0b170c080d17170f0f0c0c0e0c17170a170d0f0c170f1717,
    0x0117170a0f0b171f1f09170c0d0d0f0c0f17170a0d270d170c0f1f17]) (n := 45)
  decide +kernel

/-- 43 leaves below this path. -/
theorem tile0772 : Checked
    (route [8, 6, 0, 8, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c0d080c0f17170c0f0c17170c170f0c0c0e0e0c0f1717170c090d1f0c0f17170f0f0c0c0e0e0c0a,
    0x170f0c090c0d0f0f0c170f170c1f0e09170f0f0f0e170c0d170a090c0d080f17080f0c17170f0c0f,
    0x010f170f0e0f]) (n := 45)
  decide +kernel

/-- 26 leaves below this path. -/
theorem tile0779 : Checked
    (route [13, 7, 8, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c0f0f1f1f0c0e0d0f0f0c170f1f0c171f080c0e0d080f1f080c090e0f1f170c0e0f0c0a090f0c,
    0x011f0f0c170f0c1717170c0d]) (n := 45)
  decide +kernel

/-- 15 leaves below this path. -/
theorem tile0884 : Checked
    (route [1, 3, 4, 1, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x011f0f0f0d0f09170f0b0f0917170a170d170d0d0c0f1f0f090c0f0b0b0a]) (n := 45)
  decide +kernel

/-- 42 leaves below this path. -/
theorem tile0891 : Checked
    (route [9, 3, 0, 1, 2, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0a0c17270c090d1f1709170d170a0f0d17170f090f0c0d0d27170d170e27170d170b170e090e0d0c,
    0x0c0d27170d0f170a0d1f170d1f0d170b080f170a0f0b1f0d170d09171f08170e1f090e0d171f1727,
    0x010f1f27]) (n := 45)
  decide +kernel

/-- 58 leaves below this path. -/
theorem tile0928 : Checked
    (route [8, 4, 0, 4, 8, 7, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x1f2f0f2f0d0c090a0d0f27170a091f17270d2f0a1f0e090c0e0f0f0d0f1f0d0d0f0f270c090e0a08,
    0x090a0f0f0f0a0f1f090f0a0d0d1f171f0d0c0f170a2f270e0d17170d1f0f0f0908172f080e0d0c09,
    0x010f0f0f0d0d1f3717170f0f0e08170a0d0c090d171f1f170a170e0c090e1717170d170e]) (n := 45)
  decide +kernel

/-- 64 leaves below this path. -/
theorem tile0955 : Checked
    (route [4, 8, 9, 4, 10, 1, 7, 8, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0d0f17090f0f09170f09170d0b0f0f0d0a0d170f09170f090d171f0d0c0f170c1709170d0d0d0a08,
    0x0f0f090f0f090d17170f090d0c171717090c0d0e0a0d17270b1f0f0f0b170f0b0d0a0f170a091f0b,
    0x17170f09170b0a172709170a0a0d17170f090a170b1f2717090f0b17090a0e17170d170c0f0f090d,
    0x010f170f0f0b0a0d]) (n := 45)
  decide +kernel

/-- 52 leaves below this path. -/
theorem tile1029 : Checked
    (route [5, 11, 11, 13, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x2f0a0b370917170f090d2f17090b0a0d0c0e0a0c3f1f171f1f0d0d1717170d0a0b170f0b090a0b09,
    0x090a0d0c0f2717090d0f0f091f1f2f0c2f090d0b1f1f1f08170b0d27090b0a171f2717090b0a2727,
    0x011737571f090b0a17371f090d17272f17090a0d1727170f]) (n := 45)
  decide +kernel

/-- 64 leaves below this path. -/
theorem tile1066 : Checked
    (route [6, 3, 5, 0, 11, 3, 10, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0b080d0c0a1f1f17080c0f0f0c17090f0f0c080f0f08170f0f081f0d0d0b0f0f0c1f09080c0a090c,
    0x080f0d0a0b17170d1f08090d1f170c0f0f0808170f0f080b0f0f0c09170d1f1709171708170f0809,
    0x080f0f0d090d0a0c172f0c091f17081f0f17170c0d0b171f0b080c0f0f081708270f0f0817080f0f,
    0x010f0f0917171717]) (n := 45)
  decide +kernel

/-- 8 leaves below this path. -/
theorem tile1077 : Checked
    (route [4, 1, 6, 9, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x010f270b0f0c0f0f080f0c091f0b1f0c]) (n := 45)
  decide +kernel

/-- 39 leaves below this path. -/
theorem tile1091 : Checked
    (route [4, 5, 2, 3, 0, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x1f17090b170d0c170d171717080d170c0d2f1f170f090b170d1f0f0d0b0c170d1f0f0c170b0d090e,
    0x0117170c1f0b170d1f0f0d1f0b09170d17170f090d0d170f0d170f0d0b1f0b1f271717080b0c]) (n := 45)
  decide +kernel

/-- 18 leaves below this path. -/
theorem tile1113 : Checked
    (route [1, 9, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0117170b1f091f1f0c17170c0b17170c0f0f0c0b091f0f0f090f0c0c0927270f0c0c080a]) (n := 45)
  decide +kernel

/-- 9 leaves below this path. -/
theorem tile1136 : Checked
    (route [13, 8, 7, 8, 10, 2, 1, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x01170f0f0c170f170f080e0d0f0c0d0b170c]) (n := 45)
  decide +kernel

/-- 68 leaves below this path. -/
theorem tile1238 : Checked
    (route [5, 4, 13, 6, 2, 1, 4, 7, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0b271f082709170f090b0b080f0f0817090f0f081709080f170a1708170b170f080f0b090b090d0a,
    0x080b17270b0917170817090b171f1f080b0f170f080b0917170827090b0e1f17170b1f0817170809,
    0x1f0f090b1f0f090b080d1717081f0b09172f170c0d171f0f0c0d080f0f0b0f0b170f0b08091f271f,
    0x01171708170b1717081f091f0f090b17]) (n := 45)
  decide +kernel

/-- 39 leaves below this path. -/
theorem tile1300 : Checked
    (route [8, 0, 11, 6, 8, 9, 0, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0e171f0e09171f0e17370e09080d170f1709171f09080d0c0a0d17170d1f17090f1708170c0a0d0c,
    0x0117170f0c0d171708170c171717090a1717270e0a090f1f0a17092f0c080d170f0f0c0e0f0f]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
