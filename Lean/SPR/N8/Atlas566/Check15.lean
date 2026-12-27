import SPR.N8.Atlas566.Check08

/-!
# Kernel checks for 1040 leaves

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

/-- 93 leaves below this path. -/
theorem tile0074 : Checked
    (route [4, 10, 0, 8, 4, 12, 11, 10, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0f0d0f0d0f0a0d0b1717080f0f0809171708170e0b0c0f0f0f0f0d0f0c0f0a0d080f0d0a0b090e,
    0x0e0c0f0f170f0d0d080f0d0a0b170f170c0f17080f0d0a0b1f17170c0b0f0f0c090f0f0f08081717,
    0x0f0d0d080f0d0a0f0f0f0f090808170f0f0c0f0d0f0a080f0a0f0d0d0f0f0d17170b0817170c170e,
    0x0a0e0f170f0d0a170f0f0d0f080f0c0f0f080f0d0a0e0b090f0f0f0c0f091f170817090c0b0f0f0f,
    0x010f0f0f0a0a0f0f0c0f0d0f170b0f0c080f0f0f080f0c080f0d]) (n := 45)
  decide +kernel

/-- 57 leaves below this path. -/
theorem tile0219 : Checked
    (route [1, 9, 4, 12, 0, 11, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x090e170c170b0b0d17170f090d0f0b0f0f0c17170c0f0f0c0b17170c0f0f0c0b090d17170c0b0c0e,
    0x0a1f170c0c0917170c170c17170f0c0a090b0f0f0c0f0f0a0c17170c09170f09170c0b080e17170f,
    0x010f170f0c0f0b08170f09170c1f0f0c0b0f171f0f0d0a0d0f0f08170c0c0f170f0b]) (n := 45)
  decide +kernel

/-- 70 leaves below this path. -/
theorem tile0226 : Checked
    (route [0, 4, 12, 8, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x17170c170e0f0f0c0f0d0a170b0917170c170e17170c170e09170b0c0d17170e170c170b0c0e1f0b,
    0x170809170c0f0d0a270f0c0b0d0e170c0f0f0f17170c0f0b17170c0c0d080d17170c17170c0a170b,
    0x170c0d0d0f0b081f170c170b0f0f0f0c0e170b081f0c1f170c170b1717170c0e08170c091f170c17,
    0x010f17170a0d1708170c0f0b0f0f170f170f0a09]) (n := 45)
  decide +kernel

/-- 29 leaves below this path. -/
theorem tile0276 : Checked
    (route [1, 3, 10, 4, 12, 0, 8, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x17170c080b170f0f080c0f0f0a0f0c0f0f0f080f0d0d0f0f0c090f0f081717080f0d0d0c0e0b0a0c,
    0x011f17170f0d17080c0a170f0f080f0f080c]) (n := 45)
  decide +kernel

/-- 9 leaves below this path. -/
theorem tile0347 : Checked
    (route [12, 11, 10, 2, 12, 4, 7, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0f0f0f0c1f0f0f0c0f0b0c090d080d]) (n := 45)
  decide +kernel

/-- 43 leaves below this path. -/
theorem tile0419 : Checked
    (route [8, 2, 7, 11, 13, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0d0f0c090b0f0f080f0f080f0d0f0d0f0a0d0f170c17170b0f0d0f0a0d09170c0b0e170b0c170d,
    0x0f0f1709080f0f0d0f0f0c0f0f0f0f0c0f0a0d0e09080c0f0d170a0d1f170b170f0c171f0a170c17,
    0x010f17170a08]) (n := 45)
  decide +kernel

/-- 22 leaves below this path. -/
theorem tile0423 : Checked
    (route [4, 3, 12, 8, 9, 7, 11, 13, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f0a080d171f0f08170b0e170c170f0b0f0b170c0917171709170b0e170c0f0d0a0d0e170b170c,
    0x01170f17]) (n := 45)
  decide +kernel

/-- 67 leaves below this path. -/
theorem tile0513 : Checked
    (route [11, 3, 2, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170d0d080c0b0c08171f081f0c0d170f170c0f0d08170d0a0d1f17170c0d0f170d0c1f0f0c0a0d09,
    0x1f0c170f0c0a0d080f0f0f170c0d080f0f0f090c0f170c1717090f17170908170f0f0909170f1709,
    0x170c0d0f0f090c1f0f0c0a0d0f170d1f1f0f0f17090f0d080d0c17170c0d1f0f0d0a0d1717170e0d,
    0x01170f0f0d170d170a0d170f0f0d]) (n := 45)
  decide +kernel

/-- 67 leaves below this path. -/
theorem tile0575 : Checked
    (route [13, 3, 0, 10, 12, 4, 8, 11, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x1717080e0f0c0c0f0f090f1f0c0f0f0c0d08270c0b090e1717270f0c0809170d0a170d0f0a0f0d0d,
    0x0c0d0f0f08170c0f0f0f0908170c090f0f1f09080d170f0f0f0b0f0c080c1f0d0f0f0f0f080c080f,
    0x0d0f0f0f0f09080d170c0f0f171f0c0d081717170f0c080d0f0f170c08170c0a0f2708170c0b090e,
    0x010f0f170f0f0a0f0f170c0c0908]) (n := 45)
  decide +kernel

/-- 77 leaves below this path. -/
theorem tile0592 : Checked
    (route [4, 9, 6, 7, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0d0f0c0d0f0f0c0c0f170d0f0c0f0c1f170c0f0f0c0c0e0d08171f17080d1f0c0f0f0c0c0b0e09,
    0x0c0f0f0c0f0f0d0f0c0d170f0c0d0f17170f0c090d1f0c0d170f0c0c0f1f1f09170b1f0a0d170c17,
    0x0c0c0f0f0f0c0d0f0d1f0d0f0f0c0c0908171f0d1f170c0f0f0c0c0e0b0e370f0c0f0d0f0b170d0f,
    0x010f0f0f0a0f0c0f0c080f0b0f0d170f0c0f0f0c0d170f0c0c170f0d0f0c0f0d0f0f]) (n := 45)
  decide +kernel

/-- 47 leaves below this path. -/
theorem tile0644 : Checked
    (route [10, 9, 8, 10, 6, 7, 4, 6, 8, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170e1717170c1f0a0d0c0817170a170e170f0f0c17090f0f0e0a0d0c0f1f0d0f170c1f0c0d08090a,
    0x170c080f170c090c0f1f170f090c1f0e0d0f0f090f0f0c17090f170c0e170f0c170e0a0d0c1f170a,
    0x011f0f09171717170c1f0e0d0a0f]) (n := 45)
  decide +kernel

/-- 76 leaves below this path. -/
theorem tile0655 : Checked
    (route [0, 13, 8, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x17170c0e0a1f0c2f0f0c0f170c0b090d0a0f0f090f0d0f1709170f0c1f170c090d170c0d170a0a0b,
    0x0f0c0d170f0d170f090d170c081f0a1f170d171709170a0d1f0c17170d0a090a0f1f0c1717091717,
    0x0f0f0f0b0a170c080d0a1f0f170a0f170f0b0a0f0f090c1f0f0c080d0a09170f0d1f271709170a0e,
    0x010f270c1717170d0a170c0f0f0b170c0f0f0f0c0a170c0f0f0a0f0b0f0c090e]) (n := 45)
  decide +kernel

/-- 17 leaves below this path. -/
theorem tile0705 : Checked
    (route [13, 9, 3, 1, 2, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x01171717170f0f0a090f0c170a090e0d170c17170f170f0c0e0d0f0c170a09080f0c]) (n := 45)
  decide +kernel

/-- 41 leaves below this path. -/
theorem tile0739 : Checked
    (route [1, 10, 2, 0, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170e0c0d170f090f0f0817090e17170f0c0e080c170f090f0f090e1f1f0e0817170f080e0c0a0d0b,
    0x0f0d0f0f080f0a1f0c0d0f0f0d17170e170c0d091f0f1f0d1f0c0d0f170d170c171f0c0e171f0f08,
    0x010f]) (n := 45)
  decide +kernel

/-- 56 leaves below this path. -/
theorem tile0752 : Checked
    (route [11, 9, 7, 8, 11, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0d370b0917170f0d0d0f0f0d0f170c0f0f0f090d08170d0d0c1f0f170d1717170d0c0f0d0d0a090e,
    0x17090f0f090e080d0c0f170f091f0f09080f0b0a0b0d0f270d170f0d0f1f0f090a170f0817090d0c,
    0x010f270d0f0f08170d1f0f0d0e0f17170e0d0f0f171f0c0d0a080f0f08170e17]) (n := 45)
  decide +kernel

/-- 25 leaves below this path. -/
theorem tile0774 : Checked
    (route [2, 1, 6, 7, 8, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170c17170c0f170e0c08090d0f0f08170c170f0c170c080c0f170f0c0f0c0f170c0f0f0c0c0e0e0c,
    0x010f0f0c0f0f0f08080f]) (n := 45)
  decide +kernel

/-- 48 leaves below this path. -/
theorem tile0856 : Checked
    (route [8, 3, 4, 9, 1, 7, 0, 8, 2, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x090f0f0f0d0a1709170b0b0c0d17170d0f0f090c1f0a0d08170f0f0f17090f0a0808170d0d1f0d0a,
    0x2717090f0f0f0d0d170d0c0e171727081f0f0b091717270f0a080d17170f0f0a080d1717170a0d0b,
    0x01170f1709170a170d0d0f0f0d0f0c0d]) (n := 45)
  decide +kernel

/-- 44 leaves below this path. -/
theorem tile0858 : Checked
    (route [11, 9, 1, 7, 0, 8, 2, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0f0f0a0a090c0f170a0b0d0c080b17170f090f0d0f0d0c0d0f1f0b17171f0f090f0b0c0a0b170d09,
    0x0817170d090c0d0b0f0f0f09170d170f090f0a0c0d0f0f170d0a17091f0f170a1f0917170f0d0d0f,
    0x01171f1f0f17170a]) (n := 45)
  decide +kernel

/-- 27 leaves below this path. -/
theorem tile0906 : Checked
    (route [1, 1, 5, 4, 3, 10, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0b0c170f0b17170b17170b080a1f170b091f0f170c0d171f0d170e0e1f170d0f0f0d1f0c0d080a0b,
    0x010f0f0a0f0f081717081f17080a]) (n := 45)
  decide +kernel

/-- 4 leaves below this path. -/
theorem tile0986 : Checked
    (route [8, 7, 8, 7, 4, 11, 2]) := by
  apply checked (s := stream [
    0x010f0f0f170c0c08]) (n := 45)
  decide +kernel

/-- 9 leaves below this path. -/
theorem tile1239 : Checked
    (route [12, 4, 13, 6, 2, 1, 4, 7, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x011f17170d170917170f09081f1f090d0a0d]) (n := 45)
  decide +kernel

/-- 62 leaves below this path. -/
theorem tile1312 : Checked
    (route [2, 6, 0, 1, 7, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0c0e1717081f0f0e17170e0c0e080c0f0f171708170c0d0f0c171f081717080c17170c0c0e0e0c09,
    0x0c0c0e0c0e080f0f091f1727090a0d171717090a170f0f091717090e1f1717090e0c0d0a08171f1f,
    0x0f0c170f0f0c0c0f0f0f0c0f0f0c0c0e0c0e0f0f08170c0f0c0f0c0f170c17170c0c170f0f0c0f0f,
    0x011f0f0c]) (n := 45)
  decide +kernel

/-- 12 leaves below this path. -/
theorem tile1321 : Checked
    (route [7, 8, 9, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x010f17080f090f0f080f0f08080f0f0809080f0f0f080809]) (n := 45)
  decide +kernel

/-- 38 leaves below this path. -/
theorem tile1336 : Checked
    (route [7, 8, 11, 7, 8, 9]) := by
  apply checked (s := stream [
    0x090e171f090f1708170f170c080e0f0f0f1f17090d0a170f17170f09080d0a0e0a090c0e080c0a09,
    0x010f0f0c0f1f080f170f0f080f1f08090c0e080c0f0f0f1709080f1f171f08090e0f0f1f]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
