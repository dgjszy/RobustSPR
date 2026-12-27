import SPR.N8.Atlas566.Check42

/-!
# Kernel checks for 931 leaves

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

/-- 4 leaves below this path. -/
theorem tile0123 : Checked
    (route [5, 7, 8, 9, 5, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0117170d0f0c0f0c]) (n := 45)
  decide +kernel

/-- 52 leaves below this path. -/
theorem tile0137 : Checked
    (route [1, 3, 4, 12, 7, 11, 13, 3, 8, 5, 10, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f0c170d0f0f0817170c0c1f0f0f080c090b0c1717170c0e170c17170817080f0c0b0c0e0f0d0a,
    0x0f0a0d0b0c170f0c170f0c0b170c1f0817171708080f0a0d0c0e0f0f090f0c0f0d0f0c1f1717090c,
    0x01170f0c0f0c1f0d1f1f0f0d0d171f0d17170f0e0c0f1f08]) (n := 45)
  decide +kernel

/-- 23 leaves below this path. -/
theorem tile0161 : Checked
    (route [3, 11, 8, 6, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d1f0f0908170b170e0a1f0917270a170c17170c0e1717170e170c170b0a090c17170c0d2f17090b,
    0x01170f0f0f0d]) (n := 45)
  decide +kernel

/-- 8 leaves below this path. -/
theorem tile0196 : Checked
    (route [10, 8, 4, 11, 12, 6, 3, 2, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01270f170a1f080c171f0a0f170a0809]) (n := 45)
  decide +kernel

/-- 34 leaves below this path. -/
theorem tile0244 : Checked
    (route [12, 6, 13, 3, 4, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f080f0c0f17080f0c0a0d0f0c0b0d0f0f09170f0c0a0f0f0f090f0c170f0b0f0c0a0d0f0c0b0908,
    0x010f0f0f0f170a0c090f17090f0c170b0c0d17170f0f0c0a170c170f]) (n := 45)
  decide +kernel

/-- 55 leaves below this path. -/
theorem tile0372 : Checked
    (route [9, 5, 3, 11, 12, 4, 3, 8, 7, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x080a0d0c170f17080f17080b0d171708170e0c0b17170f080c171f170d0d171708170e0c0b090c0e,
    0x0c09171709170c0c0f0f0c17091f0f090c080b0e1f170f0f080c0b171717080b090f0f08171f0f0f,
    0x011f0f0f090f0c0b270f0f0c0f0f08090c170f0f0a0c0817170f0d0a0f0f]) (n := 45)
  decide +kernel

/-- 81 leaves below this path. -/
theorem tile0453 : Checked
    (route [8, 9, 10, 8, 10, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c1709171f0f0d0c0f0f0a091f1f0c170f0a0f0d0d0c0b0a170f0c170f0d1f0a0f0c0b0f0c0c0e08,
    0x0c0c0a0e171f0f0d1f0f0d0a0b0f0f0b0c170f0917170f0d0a1f0f0d1f0f0d0c1f0f0d090c0b0f0f,
    0x0f0c0c0f170c1717170c170f0c0c0b0c0f0f0d0f0c0d0f0f0c17170c0c170f0d0d091f0f0c0f0d0f,
    0x0f0d17170c0a170c17170c1f1f170c0c170f0d1f0a0d0b1f0f0f0a0f0f0c170d0c0b090f0f0c0f0d,
    0x0117]) (n := 45)
  decide +kernel

/-- 59 leaves below this path. -/
theorem tile0485 : Checked
    (route [11, 6, 7, 9, 3, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1f0c1f170c0827270c090d2f1f0c0b0c0f270c1709170b0f270a1f0d270c2717092f0c0e1f0b0c09,
    0x2f17090a17170d1f0d0c1f0b090a170f0f170d081717170d0a09270c0d1f17170c17170c090a0d27,
    0x0117172717090a170b0c17090f1708270d1f1f0c17170c081f0b0d1f0f170d270d2f0b0c0e0f]) (n := 45)
  decide +kernel

/-- 8 leaves below this path. -/
theorem tile0491 : Checked
    (route [5, 11, 2, 11, 6, 3, 0, 1, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01170f0c170f0c0d1f170c0927170c0a]) (n := 45)
  decide +kernel

/-- 31 leaves below this path. -/
theorem tile0516 : Checked
    (route [6, 3, 1, 12, 4, 3, 9, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x090f0b08170d0a1717082f0c271f0c092f1f0e0b0c1f0d0d0f0f17080d27270a1f0d0d1f0b1f0c0c,
    0x010f17170f17090f0f0f0c08170b0c0d080d1717170f]) (n := 45)
  decide +kernel

/-- 64 leaves below this path. -/
theorem tile0553 : Checked
    (route [2, 3, 12, 4, 1, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0f0f0c0a1f0d0f0f0f0a080f0d0f0c17270f0c170a0f0b08170d170c091f0f0c0a1f0d081f0d0d,
    0x0c0f0f170c080f0f1709080f0f0f0f170c080d170b080c090d1f1f0e170c170b0c0e0d080f17090f,
    0x0c0d0f170c0f0f0f1709080d170c0f0f0c0f170c0f170c0f0f170c091f0c09080d0e1f0b170c0f0f,
    0x010f0f0f170c0927]) (n := 45)
  decide +kernel

/-- 65 leaves below this path. -/
theorem tile0574 : Checked
    (route [6, 3, 0, 10, 12, 4, 8, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f170c081f170c0c1f0d0f0f170f0c0808170d170c0b090f0f0f0908170c0a170d0f0a0f0d0d0c,
    0x0f0f170c0f0a0d0c0f0f170c0917170c270a0c0f0f170c0d1f0c0b09080d0d0f0f0f0c270c08170d,
    0x080d0f0f0d0f170d0f0f0d0f170c17170b0d090c08170d0f0a0f0d0d0f0f0f170c090f0f170c0917,
    0x010f0f0f0f0f170c0d09]) (n := 45)
  decide +kernel

/-- 30 leaves below this path. -/
theorem tile0607 : Checked
    (route [12, 1, 11, 9, 13, 7, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d1f0c0c0f170d1f1f170d1f0a0d08370c0b27170f0f090827170c0d17170d0a0e170f0d0c170c0d,
    0x010f0f0f09170f170d0c080d0f170f0f0908170a]) (n := 45)
  decide +kernel

/-- 42 leaves below this path. -/
theorem tile0616 : Checked
    (route [10, 1, 6, 4, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170f0a170c0d170f0f0c0c0c170f0a0f0f0f0a0c0c090e171f0d1f170f0a0d170f0f0c0c0c0e0a0a,
    0x0f0a0a0f0f0a090d17170f0f0c0c0e0c171f170c1f090d17170f170c0c0e0c0b170f0f0a0f090d17,
    0x01171f17]) (n := 45)
  decide +kernel

/-- 21 leaves below this path. -/
theorem tile0631 : Checked
    (route [9, 6, 3, 1, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f090f0b27170917170e0f170a0c17080f170c09170f1f0c0a27090b0d1f17170c170b17090c0e0c,
    0x0127]) (n := 45)
  decide +kernel

/-- 44 leaves below this path. -/
theorem tile0720 : Checked
    (route [10, 1, 2, 4, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x17090d1f0d0f0f0917090d171717170d090d1727170c0e0d1f1f0f0a1f0c0e170f0a0f0c090d0b08,
    0x0c171f170e0e1f17090c1717170c0e0a0b0d0f0f0d170f0c0d0f0f0c1f170f0a170c0e0b0d090f0f,
    0x01171f170c0d2717]) (n := 45)
  decide +kernel

/-- 55 leaves below this path. -/
theorem tile0788 : Checked
    (route [13, 2, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c0e0f0f080f0c0a0817170f0f0f0c0e170c170a1f17080f0c0f0a080d170c0e170a0b170f080c09,
    0x0c0f0f080c0e0d090f1f090c1f0f0c0a0e170f0c1f0f0f080f0c0f0f0a0f170c170c0b090d0f0f0b,
    0x0117170f0f08170f08080e170c170a0e0f0c170f0c1f0f0c1f170f0c0f1f]) (n := 45)
  decide +kernel

/-- 17 leaves below this path. -/
theorem tile0920 : Checked
    (route [1, 10, 4, 1, 7, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x012f170f09170f0d17170f0d0d0a170f0d1727170f0d0d0b0a081f1f1f080a090b0a]) (n := 45)
  decide +kernel

/-- 76 leaves below this path. -/
theorem tile0987 : Checked
    (route [11, 11, 2]) := by
  apply checked (s := stream [
    0x0f090f0d0a080f0f1f0d0a092f0f090f0b0f1f09170f0a17090f0d170b08170f090f0b090a0b0a09,
    0x0f0a0f0f0f080b0f09171f080a0c090a0c0f0f080f0e1709170909080808171f0f0a0f170a09171f,
    0x1717171f0f09090d0817170f0f0f090d0f0f091709080c0f0f091f0b090c090a0f0f0f090f0f080f,
    0x010f1f08170f0f0f0f0a090d0f170f27081f170a090a0c0809170f0f09080f09]) (n := 45)
  decide +kernel

/-- 49 leaves below this path. -/
theorem tile1092 : Checked
    (route [11, 5, 2, 3, 0, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x1f0d171f0d170e0e271f090b0827170d1f370e171f17090d080d27170d3717090e170f090b0b090c,
    0x170b081f0e0e2f17270d0c3717090e171f170e170b0a1f090b09271f0d171f0d170e0e3727090b1f,
    0x012f1717170a0e0d1f17092f08170b0d272f]) (n := 45)
  decide +kernel

/-- 49 leaves below this path. -/
theorem tile1103 : Checked
    (route [2, 3, 11, 7, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x091f0b0d1f170d171709171709081f0b0d1717080e17170d17170827090d1f0f090b2f0e090e0c0d,
    0x170b0d1f2f081f0e0e371f1f080c170f090b27170e17091f0b0e091f17091f0d271f08171f0f090e,
    0x0117271f09371f090c0d271717080a2f2708]) (n := 45)
  decide +kernel

/-- 45 leaves below this path. -/
theorem tile1231 : Checked
    (route [10, 6, 8, 9, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x090b0f0f080f091f1f08170e0b0e080f0f0f0808170f081f0f090e2f0f0f08170e0e080b090c0d0b,
    0x0c0f0f17080b17090f0f0f08081f17091717080f0f08090c1f1709170e0e0b170f08271f08171708,
    0x010f0f080f09170f0f08]) (n := 45)
  decide +kernel

/-- 4 leaves below this path. -/
theorem tile1256 : Checked
    (route [13, 8, 2, 0, 4, 8, 9, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x01171717080b170c]) (n := 45)
  decide +kernel

/-- 15 leaves below this path. -/
theorem tile1331 : Checked
    (route [11, 8, 0, 2, 4, 0, 8, 11, 7, 8, 9]) := by
  apply checked (s := stream [
    0x01172f08171f0e090f0f0f170e0c090f1f0e27170f170f0e0e0d0c09080a]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
