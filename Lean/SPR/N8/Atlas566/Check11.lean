import SPR.N8.Atlas566.Check04

/-!
# Kernel checks for 1003 leaves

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

/-- 2 leaves below this path. -/
theorem tile0036 : Checked
    (route [4, 6, 3, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0c]) (n := 45)
  decide +kernel

/-- 53 leaves below this path. -/
theorem tile0063 : Checked
    (route [13, 8, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1f0f0d0a0f0f0a0c0f170f0c1f170c0a0d0f0f0c0f0c170f0c090f0d0f0a0d170c0b080f0c0b170d,
    0x08170d0f0f0a090e0f0c0c0f0f0f0f0f0c09080d170f0f0c0c170a0f0d0f0a0f0d0f0a0d1f0c0b1f,
    0x01171f0c1f0f0c0c170c171f0f0a0d17170c170f0d0a09170f0f]) (n := 45)
  decide +kernel

/-- 88 leaves below this path. -/
theorem tile0089 : Checked
    (route [11, 7, 1, 2, 11, 13, 8, 3, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f080b1f0f0b0f08170b0c270d091717170f0c090f0a0f0d0f0d080f0a0f0d0f0a0a0c0f0d0f0d0d,
    0x170a17170a17170a09170f0a0b090c170f0f080c170b0f0f0b0f0f0c0e170b0c170d0f170b1f090f,
    0x0b090d170f0f09090f0f090f0f0c0f0f090f0b090d0c0e0f0f09170c0f0b0b0c0f0f0a2709170f0d,
    0x0f1f0f0b080f0f0a0f0f080c170f0c0b170f0b0f0c080f0f0817090f0f080c1f0f0c0817170c0f0c,
    0x010f17090f0f090f0b170f09170b090c]) (n := 45)
  decide +kernel

/-- 68 leaves below this path. -/
theorem tile0184 : Checked
    (route [9, 11, 3, 1, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170a0b1f090f0f0c170a0f0f0a090c172f0a0f0f0a090f0f0a0f09170b170c0c0b170d0f0d0c0e0d,
    0x0c0f0c0b0c170f0a0d0f0f0a0f0c0f0c0d171f170b0a17170c170d17090f170a0f0d0b170d0c1717,
    0x0f090f0c0b17170c1f0f0c0c171f170f0b0c0a17091f0f0b0f0c0c0b0e0c1717170f0a0c0a1f170f,
    0x01172f0c0f1f0f090c0b170f0c0f0f0c]) (n := 45)
  decide +kernel

/-- 15 leaves below this path. -/
theorem tile0227 : Checked
    (route [7, 4, 12, 8, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0c0f0f0c0f170c17170c170c170b0908170f0d0a270d0d370c170b]) (n := 45)
  decide +kernel

/-- 48 leaves below this path. -/
theorem tile0239 : Checked
    (route [4, 6, 3, 4, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170c170e170f0e0f0d0a0d1f0c0b0f170b0f08170c0f0f0a170f080b170c0a171708270a170c0b09,
    0x0d0b170f08170c0c0f171708170e170c0d17170c17170c0b170f080c0f0d0d0a0f17170c170e0d17,
    0x010f0f0c0f0f08090f0f08171709170c]) (n := 45)
  decide +kernel

/-- 49 leaves below this path. -/
theorem tile0302 : Checked
    (route [6, 7, 2, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0b17170d17170c0b0927170c1f0b27170c1f0b090c27170c0b090d1f170e37091f0b1f0c170b0c,
    0x17170c0f0f0c0b170b17170c170e1f0b170b0c17170f0c08170a170d0f0d0f0a0d170f0f080c170f,
    0x010f1f170f1f0c1f0f0f0c0f0b0c09080d0d]) (n := 45)
  decide +kernel

/-- 77 leaves below this path. -/
theorem tile0490 : Checked
    (route [8, 12, 4, 2, 11, 6, 3, 0, 1, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170c1f170c0b0f0f0c170f0c0b0927170b0c0e0f0f08170c170a0f0d0f0d0f0a0a1f0d0d083f0c0b,
    0x0f170f0c080f0d0f0a0d0f0d0f0a0d0f170f0f0c0f0f0917170c0c080d0d0f0f0f0a170b0e0f0c17,
    0x0d0c0b171f0c090e0a08171717170b0f0a0d0e170c170f0f0b1f0a0e170c080c0f170c170f0f0c08,
    0x01171f0f0f0f0c080c0f0d0f0a0d1f1f0f0f0a0c170f0c090b1f0f0d17170f0d0f0f]) (n := 45)
  decide +kernel

/-- 37 leaves below this path. -/
theorem tile0508 : Checked
    (route [4, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170b0f0c0f0d0f0c090a17170d0f0c370f0c17170d0d0f0f0c0c0e170f0d2f170d0f0f0c0c0e0a0b,
    0x01170f080f0c0f0c0f0d0f0c0f0f0c0f0c0f0d0f0c090f170b170c0f0c0f0d0f0c0f]) (n := 45)
  decide +kernel

/-- 55 leaves below this path. -/
theorem tile0569 : Checked
    (route [8, 0, 10, 11, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1709170c170f090f0c080b170f0d170f080c0e0f170e17080c170f0e170c17170e08170c0a0d0d0b,
    0x171717090f0a0d080b17170c0f0d170a0f0a0d0c0d1f0f0a0f170b170e0d0f0f0d0c170f080f0c1f,
    0x010f0f0f0c170a0b1f0f0d0c17271717170d0b170a0d0f170c0f0f090f0e]) (n := 45)
  decide +kernel

/-- 39 leaves below this path. -/
theorem tile0570 : Checked
    (route [1, 7, 10, 11, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f080c0e0d1717170e170c0d0c0d0f0f0f0c1f0d0d1f170f09170c170f0c0e0d0f170d0c0d0a0b,
    0x011f1f0c170f0d0c0f0f0f0f0d0c0f0f09170c0d0d170f0b170c17170c170f0d0f170a0c0b17]) (n := 45)
  decide +kernel

/-- 9 leaves below this path. -/
theorem tile0620 : Checked
    (route [2, 6, 8, 2, 7, 8, 6, 4, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x010f17091708170a1f0c0f0f0f0f0c0c0e0c]) (n := 45)
  decide +kernel

/-- 59 leaves below this path. -/
theorem tile0639 : Checked
    (route [2, 3, 6, 7, 4, 6, 8, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x171f090d170c0f0f0c170e170f170c0b09170f0c0f1f0b090c0d080f0f170f0e090d1717090c0a09,
    0x17170c1f0e0b090f0f1709170c0d17170e270c270a1f0f0a170f0c0f170c0b170f0c0a0b090d0c0f,
    0x010f0f080f1717170c0c0d09170f0e0f17090c080f0f080a0f171f0c170e170a0d17170c1f0e]) (n := 45)
  decide +kernel

/-- 45 leaves below this path. -/
theorem tile0740 : Checked
    (route [8, 10, 2, 0, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x090d171f090c0f0f0d0f170f090d0c0e170f080f0f0c0e0a170f170917170c0e0b0f170e0a0c080d,
    0x0f080d0f0f0f08090c1f0a0f0f09170f0e0c1f0a0e0f0f080f0c0f0f081f0c0e0f170e0a0c170f0f,
    0x010f0f1f0d170c0d0f0f]) (n := 45)
  decide +kernel

/-- 28 leaves below this path. -/
theorem tile0748 : Checked
    (route [8, 2, 7, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f080c0f0f0f080c0e080f17080f0f0c0e1f0f0c17170c0e080c0f170c0f0f0c0f0f0c0c080a0d,
    0x010f170f0c0d1f170f0f080c090f0f0d]) (n := 45)
  decide +kernel

/-- 32 leaves below this path. -/
theorem tile0814 : Checked
    (route [1, 0, 10, 11, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170f0e0d2f0c0d17170f0e0c170d170f170c0e170f081709170f0f0b0c0e1f170f090e0a0b0c0d0a,
    0x01172717090a17170f0f0d0f0f0a0f0b170e0d0c0a0b0f0f]) (n := 45)
  decide +kernel

/-- 7 leaves below this path. -/
theorem tile0950 : Checked
    (route [3, 3, 1, 7, 8, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0127170f091f0c0a170f0c0a170b]) (n := 45)
  decide +kernel

/-- 62 leaves below this path. -/
theorem tile1118 : Checked
    (route [1, 8, 2, 7, 8, 9, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0e0d0c0f0f0c0f0f0d170f0c0c0b170c0c17170c1717370c0e170b0f1f1708170c0e0f0c0c0a0b09,
    0x1f1f0d0d170b0c17170c171f0f0f080c0e0f0d0d1f170c0b0f0c0c0e0a0b0f0f171f170f0f080c0b,
    0x0f0f0c1f0f170d0c0b0e0d0c170f0c0f170c0f170c171f0c170d0d0b170c0e0c1f1f0f0c0c271717,
    0x010f1717]) (n := 45)
  decide +kernel

/-- 15 leaves below this path. -/
theorem tile1160 : Checked
    (route [12, 13, 2, 3, 12, 0, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x010f0f0c0f0f0f0f0c0c08270c0d0f1717170f170c170b080c0d0d270c09]) (n := 45)
  decide +kernel

/-- 40 leaves below this path. -/
theorem tile1170 : Checked
    (route [5, 3, 10, 7, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0e08170c0a0f170b1f0917170b080f170b0c0f0f0b1709170f09081f0c0a090d27171709170c0d0c,
    0x011f1f0f0f0e090d270c170f0f091f0b0d170f09170c0e17170b0f170b09081f17080c0f0f0e0f0f]) (n := 45)
  decide +kernel

/-- 59 leaves below this path. -/
theorem tile1215 : Checked
    (route [4, 5, 6, 1, 2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0a0d0b0f1717090d1f0b0b0f170f08170a0b271717170b0d0a0b080f1f1f080b1f1f082f0b0b090e,
    0x17081f17092708170f090b170f08170b080b0a17170f0a17080b2717081f0b0b090d171717170c17,
    0x0127270817170b091f2f0d171f0d090a0f0f08170c170f0b17090b17170f090b080f0f091708]) (n := 45)
  decide +kernel

/-- 70 leaves below this path. -/
theorem tile1276 : Checked
    (route [9, 8, 0, 1, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x1f1f0d170b0c090a0f1f0d0f0c170f0f0c0c170f0f0c0c09271f0917170f0f090c0e0c0a0e0c0e08,
    0x0f1f0c171f0f170c0c0e0c0e090a171709370b1f0c1f17091717170d170b0c0f270c270d270b0817,
    0x0f0f0f0f0f090c0e0e0c0e0917170b0f0c17171708170b0c1f2f0f170f0f0c0c0e0c0e0c0e1f0f0c,
    0x010f0f0f0f0f0c0c0e0e0f170f0f0c0c0e081717]) (n := 45)
  decide +kernel

/-- 18 leaves below this path. -/
theorem tile1318 : Checked
    (route [1, 2, 0, 8, 9, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x010f0f0817090f0f0f0f0f0c0c0e0e0f0f0c17170f0f0c0c0e0a0817170f0f0c0c0e0908]) (n := 45)
  decide +kernel

/-- 28 leaves below this path. -/
theorem tile1333 : Checked
    (route [8, 7, 2, 4, 0, 8, 11, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0e0f0a0c0d08171709171f170f090e0a080f0f0f080c0f0f170c0f0f0f0f09080c0e0d080a090e0c,
    0x010f0f270c080f1f080f170e0f0f171f]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
