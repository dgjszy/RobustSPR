import SPR.N8.Atlas566.Check14

/-!
# Kernel checks for 962 leaves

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

/-- 64 leaves below this path. -/
theorem tile0098 : Checked
    (route [1, 11, 6, 8, 10, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f170b1f0a0c090b170f0a0f09170f0c170f0c0b0f17080a17170b0f0f080a090b0c170d0f0d0d0c,
    0x0c0f0f0a170b1f0f0b0c0d170f0b170c090b0c170f091717170c0b0f170a1f1f0a0b0c0f17170a0b,
    0x0c170f170f090c170d0b0c170d0d1f0f0f0b171f1f0b0d0c1f0f171f0b0d0c090b170f090f0f0a17,
    0x010f0f0f090c0f17]) (n := 45)
  decide +kernel

/-- 28 leaves below this path. -/
theorem tile0135 : Checked
    (route [0, 11, 13, 3, 8, 5, 10, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f090f0d0a0c0b0f0f0c170f0d0a171f0c170c0f170c0f0c0917170c1f09170c0f0d0a0b0c1f0d,
    0x01170f0f090c170f09170f090c1f1709]) (n := 45)
  decide +kernel

/-- 2 leaves below this path. -/
theorem tile0151 : Checked
    (route [4, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f170c]) (n := 45)
  decide +kernel

/-- 68 leaves below this path. -/
theorem tile0266 : Checked
    (route [5, 4, 6, 3, 4, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x171708170e0f0d0a0c091f170c170f0c0f0d0a1f0c1f170c1f0f0d0a170c0917170c0f0e1f0c0e0b,
    0x0c17170c0917170c170e170f0c170e090b1f170c17170c0b0f0f0c0e0f0d0a170f08170e17170e0b,
    0x17170c0e171709170c17170c0b0f0f0c0e0f0d0a1717081f0b1717080f0d0a1f170c170e0e0c1f17,
    0x010f0f08170c1f170c09171709170c0b]) (n := 45)
  decide +kernel

/-- 70 leaves below this path. -/
theorem tile0306 : Checked
    (route [12, 11, 5, 10, 13, 7, 2, 12, 4, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c0b170c0817170c170f0c0b170c0f0f0c0f0f080b170c080917170c17170c091f0b170c0b0e09,
    0x0c0c081f170e170b1f0c170c0b0e270f08170f0b09170b170c0f1f170c17170c0b0d170c17170c17,
    0x0f0f170c1f0c0d0f0f17170c080d1f0c090f0f08170c170f0e170c0a17170c17170b170c0a091f17,
    0x010f17170f0f0c0f0a0d0e0d17170b081f0b170c]) (n := 45)
  decide +kernel

/-- 35 leaves below this path. -/
theorem tile0403 : Checked
    (route [11, 6, 5, 11, 12, 4, 7, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c080f0d0a0b0f1f0a1f171717080c0b17170f0f080c0b091717090f17080f0f08090c0f0d0a0b09,
    0x011f1f0f0d0a170f0f08080f17080f0f080f1708090f0d0d0c17170f1709]) (n := 45)
  decide +kernel

/-- 11 leaves below this path. -/
theorem tile0454 : Checked
    (route [2, 3, 1, 2, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f170f0c0f1f170d09081f0a0f170f0f080c0e0c0e]) (n := 45)
  decide +kernel

/-- 58 leaves below this path. -/
theorem tile0459 : Checked
    (route [8, 9, 0, 10, 1, 2, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d080f0f0d170c0d27170c170a170c0d0b0f0f080f091f0b170c0f0d0f0d0f0f0a0c271f0c0b0c0e,
    0x170d0f0d080f0a0c0d27170c0d170f09170a170c0d0f0f0d0f0f0b0f0f0d0f170c170d170a0c0f0a,
    0x011717090f1f08170c0c0f0f0d0f0f0f0d0f0d0d1f0c080b170d17170b0d1f0c17170f0f]) (n := 45)
  decide +kernel

/-- 19 leaves below this path. -/
theorem tile0475 : Checked
    (route [4, 8, 11, 6, 7, 2, 3, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f17170d170c170a0d270f0a1f0c170b0d17171f090d0f17090c171709170c0827170c0a0d]) (n := 45)
  decide +kernel

/-- 38 leaves below this path. -/
theorem tile0628 : Checked
    (route [1, 2, 6, 3, 1, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0d0a170c0f0f0c2f1f0f0c0d0a0b170f0f0c0e0f0f0f0c0e171f0c0e0b1f171f170c0e0b0a0d0c,
    0x01170f0f0f0b0a0c170f0f090f0d0a1f0f090f0f17090a0b0c0f170f0f0a0e0c0d0a170f]) (n := 45)
  decide +kernel

/-- 48 leaves below this path. -/
theorem tile0642 : Checked
    (route [2, 8, 10, 6, 7, 4, 6, 8, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170e0f0a0d171717170c0b170a0d0c0f170f0e170a0d1f170a0c09080f0f1f0c090f0f0f0c09080a,
    0x0c0e1f0a0d0c0f1717170c170e0b0f0f080a0d170f0a1f170f0c0f170c0e170f0c0a0d0b0c090f27,
    0x010f170f1f08090d0f0a1717170c0f17]) (n := 45)
  decide +kernel

/-- 74 leaves below this path. -/
theorem tile0669 : Checked
    (route [9, 0, 1, 2, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x09080f0f0a170f090f0d0c170f090c1f0f0c0a0d17170f0a0c0f0f0a0c0d171f0f0f0c0c0e0c0b0e,
    0x0d0f0a0d090f170c0f0c0d170f0f090c0c1f170f170c170a0d0917171f0c170a0d0f1f170a0d270c,
    0x0f0f0f0f0f0c0f0c0c0d081f0f0c0d0f0f0f170a0908170f0f0f090f0a0d08170c0c0f170c170c0f,
    0x010f0f090f17090f0f081709081f0c0b170c1f0d170f09170a0d0f0c]) (n := 45)
  decide +kernel

/-- 43 leaves below this path. -/
theorem tile0711 : Checked
    (route [13, 10, 1, 2, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x1f0c0f170f080f0c0d0f0c17170d0f0c170f0d1f1709170c170a0f0c0d0b090f1f090a0f0f0d0c08,
    0x0c0e0f0a0f0c1f17090f0c1f27170f080f0c0f170f0c0b090f17090a0e0d0f0f080c0b171f0b0a09,
    0x010f1717080f]) (n := 45)
  decide +kernel

/-- 65 leaves below this path. -/
theorem tile0811 : Checked
    (route [0, 2, 3, 11, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c090a0d0f0f170c0a1f090f0f170c170e17170c170e081f0b0d17170f170c170e0a0d170b090c0e,
    0x17270a0c170b090f170c0f1f0c08170f0c170f0c080c0f0f0f0b0c0f0b0f0f0a1709170f09081f0b,
    0x170c09170b0f0f17090d0c0d0f0f0f080a17090f0b0f0f0a0f170c090f0b0f0f0c17090f0b080c17,
    0x010f0f090f170f0c0a0f]) (n := 45)
  decide +kernel

/-- 23 leaves below this path. -/
theorem tile0835 : Checked
    (route [8, 11, 9, 7, 6, 8, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c170f17090c0f170c0a080d0f170f170c0f0a090d1f17170f0e0f0a090f0f0f170c090e0c0d080c,
    0x010f0f0c0f17]) (n := 45)
  decide +kernel

/-- 11 leaves below this path. -/
theorem tile0898 : Checked
    (route [12, 10, 4, 1, 3, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x011f1f170f17081f090d0a0f1f0f090a082f17090e0d]) (n := 45)
  decide +kernel

/-- 28 leaves below this path. -/
theorem tile0917 : Checked
    (route [3, 8, 3, 4, 1, 7, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0a0d170b0c0f17270a0c09170f170c0d0f1f0c0d0f170f0d0c0e170f0f170d170d0a0c170b09080a,
    0x0117172717090a0f0b0c170917170f1f]) (n := 45)
  decide +kernel

/-- 43 leaves below this path. -/
theorem tile1002 : Checked
    (route [2, 3, 5, 6, 4, 2, 6, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x09170b170c170d17080c1f0d170f0f0c0c170d27170d0b1f0f0d09170f090f0b0f0c0c170d09170c,
    0x0f0f0d170b0917170f0c0c0f0f0c0b170d2708170f0f080c0f0f0c0b1f0d090c170f0b170c170f0b,
    0x01171f0d270b]) (n := 45)
  decide +kernel

/-- 48 leaves below this path. -/
theorem tile1015 : Checked
    (route [0, 5, 4, 8, 11, 2, 6, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f0c0d0a17170c172f0c0c171f170c0b1f170c0917270f0c0b0a170f0d0c2f170a170f0a09080d0e,
    0x170d0c0b170f0c1f170c270c170f0c170b080b0917271f170c0e0b0f1f17090b0c0f170f090b1708,
    0x011f0f0c0f0f0c270f0c170b1f080d17]) (n := 45)
  decide +kernel

/-- 75 leaves below this path. -/
theorem tile1154 : Checked
    (route [3, 0, 8, 10, 12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0817090a1717080c1717080f0f08091f0c0f1f080d0a0b17170a1f0b170c0c17170b0f0a0d0d0e0c,
    0x0c0f170f0f080c17170c0f171f080d170c0a0b0d0f1f170b0d170c0c0f170a170f0f080a0c170f0f,
    0x17091f0d0a0c0b0e0c1f170b0f0d170a0d0d1f17170f0c0a1f0f0c0f171f0a0e170c170d0d0b0e17,
    0x010f1f170f170f170c080d0b0c0d171f0c17170c0f170c1f17091f0f0f08]) (n := 45)
  decide +kernel

/-- 36 leaves below this path. -/
theorem tile1181 : Checked
    (route [5, 11, 2, 3, 8, 6, 9, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170c1f17081f090b080d17170c0f0b2f1709170c2717090b1f170c1f0b080d091f17092708270b0c,
    0x0117170c0f0b1f08170b1f17081f091f17081f090e1717081f090b270c371f08]) (n := 45)
  decide +kernel

/-- 5 leaves below this path. -/
theorem tile1236 : Checked
    (route [9, 8, 11, 0, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x011f0f091f270e1f090b]) (n := 45)
  decide +kernel

/-- 10 leaves below this path. -/
theorem tile1242 : Checked
    (route [9, 1, 4, 7, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x01172717090a170f170b1717081f0b0b0a1f090e]) (n := 45)
  decide +kernel

/-- 60 leaves below this path. -/
theorem tile1332 : Checked
    (route [1, 7, 2, 4, 0, 8, 11, 7, 8, 9]) := by
  apply checked (s := stream [
    0x1709170f09170f1f0a090a080d0c1f17092f0f0f08171709171709170f090e080d0a0c090e0a0e0c,
    0x0d0f0f0c170f0917170e171f090c0a0d0827171709170b1f170f1717090a0d0c080a090f1f081f0f,
    0x01271717090f17170e0c1f170b090e0a271f171f082f170b090e0a0f2717090a17090f1f0f17090c]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
