import SPR.N8.Atlas566.Route

/-!
# Kernel checks for 964 leaves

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
theorem tile0056 : Checked
    (route [5, 11, 3, 6, 8, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x012f0f0c]) (n := 45)
  decide +kernel

/-- 66 leaves below this path. -/
theorem tile0075 : Checked
    (route [11, 10, 0, 8, 4, 12, 11, 10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0d0a17170817090f0f0f08080f0f080f0d0f0d0f0a0d0b0f0f0f0f0f080a08080f0d0a0c0e0b09,
    0x0d0b0f170d0f0d0a0c0e0f170f0d0a1f0f0f0d1f0f0d080b0f1f080f0d0a1f17170f0d0f0a0d0b17,
    0x0b0e0f0f0f0f0908080f0d0a0f1f0f0d0f0a0f0a0d0f170d1f090f170d0f0f0f080f0a080f0a0f0d,
    0x011f0f0f0d0f0f0d170f0d08]) (n := 45)
  decide +kernel

/-- 55 leaves below this path. -/
theorem tile0102 : Checked
    (route [5, 1, 7, 11, 13, 8, 10, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c09170f0b170a17080c0e170c0b0f0f0c0f0f0a0f0c170f0c090f0c0b091f0d0b0c170a170d1f0d,
    0x1f0c0f0d171f0c090b090b0c0f0f0a0f090f0f0f080c0f170b0c17170b0f080f0c170f0f080c171f,
    0x010f1f0c170f0f090c090f0f09170f0f0a1f170a0f0f0c080c0b170d170f]) (n := 45)
  decide +kernel

/-- 19 leaves below this path. -/
theorem tile0179 : Checked
    (route [13, 8, 10, 11, 9, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0117170f170c0a0f0b17090a1f0f0c0c1f0f170c0f0b0a1f0c0d1f270f0d170d0d2f0f0c0c08]) (n := 45)
  decide +kernel

/-- 27 leaves below this path. -/
theorem tile0222 : Checked
    (route [9, 5, 11, 12, 0, 11, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d2f08271f090e0f270f0b0a170b27090b0c171f17090a1717170917080a2f0e0c1f0f09170b0b09,
    0x011f1f17080a1f0b0f17170f0d0a]) (n := 45)
  decide +kernel

/-- 65 leaves below this path. -/
theorem tile0256 : Checked
    (route [11, 6, 3, 12, 4, 7, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c0f0a0a0f0f080f0f080f0a0a0917170c17170c091f0f0e0f0d0f0a0a0b090c17170f0a080d0d,
    0x09170f0d0f0d0f0a0a0b090f0f0817170c0b0f0f0d0f0d0f0a0a1f170c170e0f1f080a0b0f0f0c0f,
    0x0a09090c090d080d1f0f0f0d0a0f0f0f0f0c0f0a0d08170f0d0a0b0f170a0f0f0a0917170c17170c,
    0x010f0f0f0f0f0f0f0f0f]) (n := 45)
  decide +kernel

/-- 31 leaves below this path. -/
theorem tile0267 : Checked
    (route [12, 4, 6, 3, 4, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0a09080f17170a080f0f08170e0f0f08170e0a090c0f0f0f0a0f0e0f0f0a0f0e09081f170e0c0b0d,
    0x010f0f0f0f0f1f0f0f080a0d0d0817170c170f0c0f0e]) (n := 45)
  decide +kernel

/-- 13 leaves below this path. -/
theorem tile0333 : Checked
    (route [12, 13, 12, 9, 4, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f0f0c170f170f0c08170c0d0f1717080f0f080b0d170c090e]) (n := 45)
  decide +kernel

/-- 45 leaves below this path. -/
theorem tile0371 : Checked
    (route [2, 5, 3, 11, 12, 4, 3, 8, 7, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x080c1717081f0c0b171f0c0f17081f0c0b090c0e171f170f0b0c170a0f0d08170a0f0d0f0d0f0a0d,
    0x0f080c080d170f09170c0c1f0f0c0f0f0c0f0f0a09170c0b080e170f1f080c170f0f080c091f0f0f,
    0x010f0f090f0c0f0f0f0f]) (n := 45)
  decide +kernel

/-- 11 leaves below this path. -/
theorem tile0409 : Checked
    (route [12, 11, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f170f1f0f0e170f0f0f0f0f08090d080c090d080d]) (n := 45)
  decide +kernel

/-- 6 leaves below this path. -/
theorem tile0464 : Checked
    (route [4, 6, 0, 2, 3, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f170f0a0f0c0f0f0c0c0e]) (n := 45)
  decide +kernel

/-- 36 leaves below this path. -/
theorem tile0518 : Checked
    (route [4, 10, 1, 12, 4, 3, 9, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f0c1717080b170c0a0e0f0f0f081f0b0e170c171f0f0c0e170c080917170f0b080f0a0f0a0d0d,
    0x01170f0f0c0f170a0f0c08170f0f0808170c090d1717080f0c171717080b170c]) (n := 45)
  decide +kernel

/-- 26 leaves below this path. -/
theorem tile0548 : Checked
    (route [8, 11, 10, 2, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d0f0d0f0d0c0f170d170c0a0f0f0f170f0d0d0f0a0d0c0f0f0d170c0d0f170f08090f0c0f0c0d08,
    0x010f0f0d170f0c0f0c0d0f0f]) (n := 45)
  decide +kernel

/-- 84 leaves below this path. -/
theorem tile0599 : Checked
    (route [8, 0, 10, 11, 1, 11, 9, 6, 7, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d170f17080f0f0b09170a0d0d0c0f170d1f0f0f091f0c170f0c0f0f0b09080f0f080a0d0d0c0e0b,
    0x1f0c081f0f0c0c090b0d0f0f0c170f0e170c170f0f0c09170c080d0f0f080c0a0d0f170f0d0d0f0f,
    0x0f0c170c08170f0f080c091f17090c0f170c0f0f0c0e17170c0f0f0c0e08171708170c0c17270c17,
    0x0f0c170a0e0f0f0d171709170a0d0c0b0f170f0f0c0d0d171f1f0e0d17170e0c170c0f0f0e1f0c0f,
    0x010f170c17170a0f]) (n := 45)
  decide +kernel

/-- 67 leaves below this path. -/
theorem tile0624 : Checked
    (route [6, 8, 2, 9, 7, 8, 6, 4, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170b17090f0c0f0f090f080f0c0b0d17170f0c170817091717091f080b0d17170b170f0c0c0c0e0c,
    0x09170f0c170f0c0b17170b0c0f0f0b170c09080d0f170c17081f091f170f0c170827090d0c0b1f0f,
    0x0b0f0f0c1f0b0c1f0f0c1f0917170e270c17170c090b1727170c0b0c0a170f0c17170c0b171f0b0c,
    0x011f170f0c0b1709170c17170c17]) (n := 45)
  decide +kernel

/-- 25 leaves below this path. -/
theorem tile0730 : Checked
    (route [12, 7, 8, 9, 4, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0e0d0e0f1f170e0e0c0d1717170c0d1f270b170c2f170e0f0f0c170e0b17170e1f170e0b0c0e0d09,
    0x010f170d1f17170f0c17]) (n := 45)
  decide +kernel

/-- 63 leaves below this path. -/
theorem tile0857 : Checked
    (route [10, 4, 9, 1, 7, 0, 8, 2, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0d17170f1f0817090b0d1f17091727170f0d0a1f170f0d0a090d0b0c171f0c0f0f0c0d170a0d0b09,
    0x270c171f0c090b1f1f09170f0f0d0f0a0d27170f0d0a090b0c0d170f0d1f0c0f0a0d080b17170f0a,
    0x0c170f09170a0d0b0f0f0f0d0d0f0f0d170c0d170f0d0a0f0f170d0f0a0d1f0f0c0f0a0d09171f17,
    0x010f0f091717]) (n := 45)
  decide +kernel

/-- 59 leaves below this path. -/
theorem tile0913 : Checked
    (route [0, 4, 11, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x27090d0f171717090d0d170f0c17170c0817170a170d09170f090d0d0f0f0c0f170a090e0a0b0a09,
    0x170a171f080b09170e170a0d0c0a2717090f0f0f0c0f0f1f0a0c0f1f0a090d0b2f1f1f0f091f0b0c,
    0x010f0f090f170c1717091f17270a0c47090a0d0b170f0f090f170c17170a090b170a0d1f1f17]) (n := 45)
  decide +kernel

/-- 71 leaves below this path. -/
theorem tile1032 : Checked
    (route [10, 5, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f0d0f0d0f0a0f0d1f0c08170f0c0f0d170c271f170c0f0a08170d170a170d170d170f0c0c0b0909,
    0x0c0d08170f0c170d0f0c0c0b270f0d0f0d27170c170d0f0f0c0d170f0c0c0e170f170c170c0b170a,
    0x0d0f0a170d17170b0f0d0c0f0f0b1709170c0d1f17170908170a0f17080f0a0c1f0d170a170d170f,
    0x011717170c08170a170d1f0d0f0f080f080c1717090f]) (n := 45)
  decide +kernel

/-- 39 leaves below this path. -/
theorem tile1173 : Checked
    (route [10, 10, 7, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0c0e0b0c1f0f0f0917081f0a0d1f0c0d0f170c170f0f080c0f0f08170c0c0c171f0f0a0d170c0d09,
    0x011f170f0f0d0c0c170f0f0c0c17170f0f0c0f0a0d0e170c170f170c0f0d0f0a0d1f1f0a1f0c]) (n := 45)
  decide +kernel

/-- 62 leaves below this path. -/
theorem tile1185 : Checked
    (route [9, 3, 8, 6, 9, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x080817090b1f17170c0d17170817090f090b081717170d0c090f1f0c090b171f27170f0c0c0e0e0c,
    0x080d27090a17171717170c0c0e0a1f0d0c090f17170c17090a17170c0d170f08170817090f09170f,
    0x080a1f0f0927170c0a27171f1f0c0e0a080c172f170c0d17270d09172f17090d08270c0d1f171f17,
    0x0117271f]) (n := 45)
  decide +kernel

/-- 45 leaves below this path. -/
theorem tile1220 : Checked
    (route [13, 4, 5, 0, 6, 8, 2, 4, 0, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x081f09170f090b090b0f1717090b170a1f0c0f270b170c08170f081f17091f081f17090b0b090a0d,
    0x091f0b0d171f0f0a1f09170f09080b170f09170809170f0c1f0b2f092717090817170817090b1717,
    0x01170f09170a0f0f0b17]) (n := 45)
  decide +kernel

/-- 37 leaves below this path. -/
theorem tile1245 : Checked
    (route [11, 0, 6, 2, 8, 4, 7, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x091f27090e0c0d0a090d1f0f170d170e0c0f271717091f0e0c0b170f0917170f09170e0d0a0b090e,
    0x010f17170d0d27171f2f090d0c1717170e0d0a1f1709170f090b1f170c1f1f0e1f1f]) (n := 45)
  decide +kernel

/-- 10 leaves below this path. -/
theorem tile1334 : Checked
    (route [9, 4, 0, 8, 11, 7, 8, 9]) := by
  apply checked (s := stream [
    0x01171708170917270f1717080c17090e0a082709]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
