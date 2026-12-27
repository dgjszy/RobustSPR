import SPR.N8.Atlas566.Route

/-!
# Kernel checks for 963 leaves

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

/-- 55 leaves below this path. -/
theorem tile0027 : Checked
    (route [2, 3, 1, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170c0f0d0f0f0c0c0f170a0f0c0f090f0d0f0f090c171f0f0f0c0c0e0b090f0f0f090f0f0c0c0e0b,
    0x170d0f170a0f0b09170c0f0f0d0f0c0f0a0a17170a0b08170f0c170b0f170d170c0f0d0a170b090e,
    0x01171f17091f0a170b0e0f0f0a170b09170c170b0f170c0f0b0f0d0f0f08]) (n := 45)
  decide +kernel

/-- 2 leaves below this path. -/
theorem tile0176 : Checked
    (route [3, 11, 9, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x012f2f0c]) (n := 45)
  decide +kernel

/-- 27 leaves below this path. -/
theorem tile0197 : Checked
    (route [11, 11, 12, 6, 3, 2, 11, 8, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0a2f27090f1f081f0f0a0d0a0c0b0d171f0c27171717080a1f17081717170d0b2f090a0c0d0b09,
    0x010f0f170808271f092f1f0f1708]) (n := 45)
  decide +kernel

/-- 42 leaves below this path. -/
theorem tile0216 : Checked
    (route [6, 5, 10, 2, 4, 12, 0, 11, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0b170e1f0f0b0f0e0c17170c0b1717091f0c17170c170a0f0d0f0d0f0a0d1f0b0f0f0c0f0b0e090c,
    0x170b171f0f0d0d170b0c170f0b170f0b0917170b0f0f08170b090c17170c170b170e0b090f0f0817,
    0x0117170b]) (n := 45)
  decide +kernel

/-- 84 leaves below this path. -/
theorem tile0242 : Checked
    (route [3, 5, 6, 13, 3, 4, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0a0d1f0c0e170c0b090f17170c0e170c1717080f0c0b0f0f08170b0f0f0b08170c091f0d0a1f0c09,
    0x0d0a1f0f0f0c0a170c0f0f0a0f0c080f0f08170c17170a08170c0b17170c0f0c1f0f0c08170f1717,
    0x170f08170c0e0f0c080b170c0f0f0f08170b0f0a0d1f0c170f0f08170c170f0c0b0e170c080f0c17,
    0x0f0f0c170f0c0a0917170c0c0f0f0f08170c17170c090e170c08170f08170c0f170a170c09170c0f,
    0x01170f0c170f0c0a]) (n := 45)
  decide +kernel

/-- 64 leaves below this path. -/
theorem tile0277 : Checked
    (route [8, 3, 10, 4, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f080f0f080c170f0f080c090f0d0d0b1f170c1f080f1708170f080f0f0c0e0f0d0d0b0c0a0e0c,
    0x0e170f0f080c1f1f0f0f080c0d0f0f080f08091f170c170f0c080c0b0f0f080f0817090f0f0f0808,
    0x170f0d1f090f0f081f091f1f171f0c0f0f08090f0d0d0b0c0e0a0f170f0c0f0f0917170a0f080b0a,
    0x0117170f0917080c]) (n := 45)
  decide +kernel

/-- 41 leaves below this path. -/
theorem tile0295 : Checked
    (route [10, 8, 11, 12, 10, 4, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0a170c170f0c0f0c17170f080b170c0a0f0c08170f0c1f1f0a170c0b0f170a170c08170c090e0b,
    0x0f0f0c0f0c1f080b170f170a0f0c0f0f08081f0f0c090e0f0c0f170f0c0b170c0f0f0817170c0b17,
    0x0117]) (n := 45)
  decide +kernel

/-- 51 leaves below this path. -/
theorem tile0391 : Checked
    (route [12, 11, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f080a0b090c0d0a0e0c0b0f170c1f1f17080c2f17270a17170a090c1f271f090c080a0b090d0c,
    0x0c0a271f17080a171f0a170f0d1f0f0d0a0f0f0a080a171f17090c0f1f0c1f27090f0f081f081f1f,
    0x011f1f170917170a0f170a090c0d0f171f0908170f17]) (n := 45)
  decide +kernel

/-- 2 leaves below this path. -/
theorem tile0392 : Checked
    (route [5, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x01271f0d]) (n := 45)
  decide +kernel

/-- 59 leaves below this path. -/
theorem tile0424 : Checked
    (route [11, 3, 12, 8, 9, 7, 11, 13, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0b080c170f1f0c080f1f0f0d0d17170f0c0a080c171f080f1708170c0c1f170c0b0b090e170d0a0d,
    0x2f0b170f0d1708171f17090e0b270b0c0917270a17170c090f27080f170d1f171f0f0a0d0e0f170d,
    0x010f170f0f17090c080d17170c1f17082f17080c171717080c0f170c170d0f0d0d0a0e1f270c]) (n := 45)
  decide +kernel

/-- 24 leaves below this path. -/
theorem tile0452 : Checked
    (route [1, 9, 10, 8, 10, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0e17170a0f0c0f170a0f0f0c0f0d17090c0f0f0c0c17170a170f0d170f0d0c0c170f0c0c0a0e0b,
    0x011f1f1f0c170f0c]) (n := 45)
  decide +kernel

/-- 9 leaves below this path. -/
theorem tile0502 : Checked
    (route [5, 4, 9, 11, 3, 6, 7, 1, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f09170b1f0c270f0c0a17170a170c09]) (n := 45)
  decide +kernel

/-- 51 leaves below this path. -/
theorem tile0524 : Checked
    (route [1, 11, 3, 9, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0b0c170f0b170f170c0d0a0f0f0a170b0f170d0a0c270f0f0a0f0b0c0f0f0a0f0b0f0f0a0c0a080d,
    0x1f0c0a090d0f1717170d0a170d0d171f1f1709170f0b0b170d0d0a08171727170d0d170f0b090c0e,
    0x0117171f1709171f0f0b0c0b0d0a2727271f080c1717]) (n := 45)
  decide +kernel

/-- 81 leaves below this path. -/
theorem tile0670 : Checked
    (route [7, 1, 2, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0a1f170d0f170c0c0e0c0b0e170f090f0a1f0f0c1f1709170a1f0f0a0c0b0f170f0f0c0c0e0c0e0a,
    0x0d0f0f0f0c0d0a0c270f0f0a0d0f170c0d0f0f0d0f0f0c0d0a0f170f0c0d170d170f0a0d0c090f0f,
    0x0c0d170f0c0d1f0f0c0d0917170f0d0f0f0c0c0e0c1717170c0d17170f0f0a0e0c0d170f0d1f0f0c,
    0x0f0f0c0f0c09170d170d1f17170f0c170a0e0f0c0b0d170c0f0f0d0f0f0c0d1f0a1f0f0d0c0f0f17,
    0x0117]) (n := 45)
  decide +kernel

/-- 68 leaves below this path. -/
theorem tile0787 : Checked
    (route [8, 6, 2, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f080a0f1f0f0f0c0f0f0c0c0e0e0c0b080f0f0f08080f0f0f0f0f0f0c0c0f0b090e0c0f0a080a,
    0x0a090d171f1717170c0e170a090d0c0f170f0c0f0c17170c0f0f0c0c0e0e0c0f0f0f090817170c0c,
    0x0b08090e0c0f0b080f0a0f0f080f0f0f08080c0f0a0f170f0c0f0f0c0c0e0c09171f1f0f0f0c080f,
    0x010f0f0f0f0f0f0f0f0f09080f0a080f]) (n := 45)
  decide +kernel

/-- 49 leaves below this path. -/
theorem tile0827 : Checked
    (route [13, 5, 4, 11, 9, 0, 6, 8, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x1f270b080c0f0f080f0f080f0f0c170b090e0f1f090c0f1709170f0c171f0b090e0f17090c080a09,
    0x09170f0c0a0f17080c080f270a0f0b0f0f0e0f0b0917170f0b0e170b0f0f0b170b0908171f17090e,
    0x01170f1f090e170a170c170f0c1717170c0e]) (n := 45)
  decide +kernel

/-- 14 leaves below this path. -/
theorem tile0845 : Checked
    (route [11, 1, 2, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x01270f0f091f0f170d0f0f0a170b080c080f0d0a0f0f0b0f0b090f09]) (n := 45)
  decide +kernel

/-- 39 leaves below this path. -/
theorem tile0854 : Checked
    (route [2, 1, 7, 0, 8, 2, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0f0d171f0f0d0d170d0c0b09171f0d170f0f0f090c080f0d09171f0f0d0d0f0d0c0f0f0f0d080a0b,
    0x010f170d170f0c0d0f170d0f0f0d0c0f170d1f0f0d0c080b0f17080a0f1f0c170d0f170f0a0d]) (n := 45)
  decide +kernel

/-- 59 leaves below this path. -/
theorem tile1061 : Checked
    (route [8, 11, 7, 9, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0a090b2f0e0e0c0d0f2717090d1f1709170f091717170c0e0a1717170c0e090c0d1f170817090b0b,
    0x0f08170c090e17171708170c170f0c090e0b2f1717080c1f1717080c0917170c1f170c0a1f17170c,
    0x010f1f171f0817170f17080d0e0b0c0d271f0817170809171f17080a27090b171f0f0c1f0817]) (n := 45)
  decide +kernel

/-- 59 leaves below this path. -/
theorem tile1083 : Checked
    (route [0, 11, 12, 8, 6, 9, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0b1717080f0c0c0d17170c1f09170b170c0b171f170817170c17090b0d1f0c27170c0b090e0c0b0a,
    0x0c0b0c27170f094f1f090c0d1f170917090b1f0f0c0f0f0c170c27170f080c170f0c1f0817170c09,
    0x010f0f0f0c0c271f1f0c1717170c0e0b0c0b1f0f17170c0b0c090f170c0f0f0f0c1709170f0c]) (n := 45)
  decide +kernel

/-- 9 leaves below this path. -/
theorem tile1147 : Checked
    (route [4, 12, 5, 13, 10, 3, 12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x01271717170a0e08171f1f080e092f0b170c]) (n := 45)
  decide +kernel

/-- 28 leaves below this path. -/
theorem tile1172 : Checked
    (route [11, 12, 3, 10, 7, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x17170b080c1717080d171f0d1717270c081f0d0c0917170f170c08090f0f0c0d0a1717091f0c0d0d,
    0x010f0f170f0f0f0f090c09080d0d0f0f]) (n := 45)
  decide +kernel

/-- 18 leaves below this path. -/
theorem tile1247 : Checked
    (route [11, 7, 6, 2, 8, 4, 7, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x010f0f0d0f1f0c170e0d17270c1f1f0f1f1f0e0d0c0d0a17270c170f170f0e0c0d0a0e09]) (n := 45)
  decide +kernel

/-- 28 leaves below this path. -/
theorem tile1275 : Checked
    (route [13, 7, 2, 8, 0, 1, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0f0c0f0f08090f0f0f0817090f0b0a1f0c0b0e0d27170b1f1709170f090c271f0c0b0e090f17090c,
    0x011717170c0a170b170c17170c0f0f08]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
