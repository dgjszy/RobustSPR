import SPR.N8.Atlas566.Check46

/-!
# Kernel checks for 953 leaves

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

/-- 35 leaves below this path. -/
theorem tile0127 : Checked
    (route [1, 4, 12, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c170f0c0b090a17170a0f0b0c0d270f0c08171f0f0c0f0f0c090a170c09170f080f0c17080f0c0b,
    0x011717170c0f0f0c090a170c17170c170b2717170a0c170f08170c0b1f0f]) (n := 45)
  decide +kernel

/-- 5 leaves below this path. -/
theorem tile0175 : Checked
    (route [4, 9, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f171f0f0f0c0c0e0e]) (n := 45)
  decide +kernel

/-- 19 leaves below this path. -/
theorem tile0181 : Checked
    (route [5, 2, 11, 3, 1, 10, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f170c17170f090f090c0b1717091f170c0f0a08170d0c270a270d1f0d1f0f0c0d1f170d0a]) (n := 45)
  decide +kernel

/-- 77 leaves below this path. -/
theorem tile0224 : Checked
    (route [7, 11, 1, 11, 3, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170a08170d0f0d0f0a0d0f170f170f0e0c09080f0a0f0d0f0d0a0c0d0f0f0c170f090f0c0d170a0d,
    0x1f0b0c0d17170c0b080f0f0f0908170f0f0f0f1f090d08170b0d080c0e090f0f091f170f090f0b09,
    0x170d170b170d0b1f171f0f170f0e08170b0c0d080f0f170c0d0f170c0f0f170908170f17170c080e,
    0x010f0f0f171f0a09080d0f170a170f17090f0a0d0817171f0908170a170d0f0a0d17]) (n := 45)
  decide +kernel

/-- 4 leaves below this path. -/
theorem tile0363 : Checked
    (route [10, 4, 12, 0, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f170c0f0f0c09]) (n := 45)
  decide +kernel

/-- 45 leaves below this path. -/
theorem tile0425 : Checked
    (route [10, 12, 8, 9, 7, 11, 13, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c0f0f0f0f0908170c0d0f0f0d170c0f0f0c0f0d0a1f0c1f0f0f0c170f0d0a0b170c090d0e0b0c,
    0x170c170f0d0a17170f0d0a090f0f0a1f1f0c1f0f0d0a0e171f1f0f0d0a0b090c0d0b170f0c0f0f09,
    0x010f170c0f0f170c080f]) (n := 45)
  decide +kernel

/-- 12 leaves below this path. -/
theorem tile0487 : Checked
    (route [4, 6, 3, 0, 1, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0117170a0f0c0f0c171f0d0f0c0f0f0a0c170f0d0f0c0a0e]) (n := 45)
  decide +kernel

/-- 34 leaves below this path. -/
theorem tile0623 : Checked
    (route [1, 2, 9, 7, 8, 6, 4, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c1f0f0f0c0c0e0c0e1f1f0f170e0c0d171f0f1f0c0c0e0c1717170f170f0f0c0c0e0c0e0c0b0b,
    0x010f171f170f0c0b0d0d0f0c170f0c170f091f0c1f0f09270c0b0d17]) (n := 45)
  decide +kernel

/-- 61 leaves below this path. -/
theorem tile0640 : Checked
    (route [9, 3, 6, 7, 4, 6, 8, 11, 10, 3, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f171f170b0c0a1f09170f0c1f1f0c171f0c0e2f080d0f171f0c0d090c1f17171f0c1f090a0c0b09,
    0x090c0f170c0f0e0e1f170e0b0d090c17170c270f0e090f0f091f170e170f0e1f0c170b090d0c080a,
    0x170f1f0c17081f090a0c0f170c0f0e0f172f0c170e0d090f17170c0f0f0c0e0d17170c171f091717,
    0x011f]) (n := 45)
  decide +kernel

/-- 11 leaves below this path. -/
theorem tile0671 : Checked
    (route [2, 0, 8, 2, 3, 8, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x01270f0a1f1709170a1f0f0a0c0f170f0f0c0c0e0c0e]) (n := 45)
  decide +kernel

/-- 28 leaves below this path. -/
theorem tile0778 : Checked
    (route [8, 6, 7, 8, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0d0c0f1717080f0f0c0f0f0c0c0e0e0c0f0f0f0f0f080808080f0f0c0f0f170f0f0c0c0e0e0c090a,
    0x010f170f0f0f0c08090d0f0f17170c09]) (n := 45)
  decide +kernel

/-- 67 leaves below this path. -/
theorem tile0783 : Checked
    (route [3, 0, 10, 9, 1, 6, 2, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x17170e1f1717170e1f0a0d0b090c0e0c1717170f0c27170a090d0f17090c0f0f0f0f0c0c0e0c0e0c,
    0x080f0f0c0f0e0f0a0b090a0d17171f170a091f0c0d0f0f08170e17170f0a0f0f0c170e1f0a0b0d09,
    0x080f0f080e0f0f080f0f080e0c170f0e0f0f0e0c0f170c170e171709170f090e0c0b090f0f080f0f,
    0x010f0f17170e090f170e0c0d171f]) (n := 45)
  decide +kernel

/-- 48 leaves below this path. -/
theorem tile0799 : Checked
    (route [7, 10, 9, 4, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x170f0c0f0f0c0c0e0c0e170f0a0f0c1f1f17170c0b0f1f0b090d1f0f090c0f0f0f0f0c0c0e0c0e09,
    0x0d170c171f0c17170c0a1f0f0c0c17170c17170c0a170f0a0c081f1f0c1f170c081f0f0c0c090d17,
    0x010f0f0f0817090f0c0d0f0c171f170c]) (n := 45)
  decide +kernel

/-- 75 leaves below this path. -/
theorem tile0808 : Checked
    (route [7, 10, 3, 9, 4, 11, 6, 1, 9, 1, 7, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x17081f0837090b0c0e170f0f0c0f0b0f0f0b090a0f170a170f090b0c1f0f170c1f09270b0c0e090d,
    0x27090f0f0f080e170f08090c0b0f1717080a27090f170c170e0f0f0c0f0e080f170c0f0f0c08090f,
    0x1717170c0d0c090e171f0c0f170c090f170a170c170f0c0f0c080f0f0f080a170c090a0f0f170c0a,
    0x01171717170c0e170c0d0f170e170c0917270c0f271f0c0f170c0e0d0c17]) (n := 45)
  decide +kernel

/-- 59 leaves below this path. -/
theorem tile0888 : Checked
    (route [10, 4, 1, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0c170d0d0c0f0f0a27170d170a0c0f170c0d090d0a0b0f0f0b170f1f0c1717270a0c170d0d0b0a09,
    0x090f17170c17090d1717270c171f0c090d0c1f17170f0a0c1f0d0b0f0d171f1f0c0b1f0d1f0a0f17,
    0x01170f0f090f170a17090a0b171f1f0d0a27171f17170d1f080c1f1708090d0a0b1f0f1f0a0b]) (n := 45)
  decide +kernel

/-- 58 leaves below this path. -/
theorem tile0894 : Checked
    (route [10, 7, 1, 2, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x170d170a170f0f0d170c0b0f17170c0b09270a0d27170c0f17170c0b0f0a0f0f0f0d0c090d0e0d0c,
    0x0d0a1717090f0d1717090f0a0f0f090d0c0e0d0b0f170f090f0f0f0a080f17091f0d0f0a0d0b0d17,
    0x010f0f090f170f170c170a0d0d170f091f0f0d170917170d1f0f0d090c0b170f0c171709]) (n := 45)
  decide +kernel

/-- 38 leaves below this path. -/
theorem tile0899 : Checked
    (route [11, 1, 3, 9, 4, 8, 7, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x170d1f0e0c0a171727170d170e0c0a0b0f1f170b0a09080d17172717092f1709081f0e0d0a17090b,
    0x012f1709171f27170d1f0e0c0a1f171717080a0c170f090e0b1727170b0a0917170f170a]) (n := 45)
  decide +kernel

/-- 16 leaves below this path. -/
theorem tile1027 : Checked
    (route [4, 13, 0, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x011f1717090f0c0a170f0c1f09170f0f0b0a0f0c1f0f0c090f0d0a170d0d170c]) (n := 45)
  decide +kernel

/-- 22 leaves below this path. -/
theorem tile1099 : Checked
    (route [5, 2, 3, 4, 7, 8, 2, 4, 11, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x270d170b171717080f0c27090e170b171f170e0d170b1f17090f0b081f0c2f17082f0b1f0c090e0d,
    0x011f1709]) (n := 45)
  decide +kernel

/-- 33 leaves below this path. -/
theorem tile1112 : Checked
    (route [11, 11, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f1f170e0a0917171f270b0c0a2709081f1f270c1f270c080a27090b0d0c0b0a171f270f090b0a09,
    0x011f0f0f170f0817090b0b271717170c0d1f1717270a1f0e0a0c]) (n := 45)
  decide +kernel

/-- 27 leaves below this path. -/
theorem tile1128 : Checked
    (route [13, 4, 8, 11, 3, 2, 1, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f1f0f090a171717170c0d0a0f170c090e0d0f270a0f0b0b17170c0f0b17170f0f0c0d170b0a0d08,
    0x0117270f091f1f0f0b0c1f0d0d0a]) (n := 45)
  decide +kernel

/-- 76 leaves below this path. -/
theorem tile1197 : Checked
    (route [12, 12, 11, 1, 6, 2, 7, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0f170d080d1f0c0b17170c171f170c170f0a0a0d1f0c0b090f270d2f09270b170c1f0b0b0d0c0e08,
    0x17170d0a090d1f0c0f1717090d170c0b0b0f1717091f1f17170b090d0c0d0f170c0f0f091f0c0f0f,
    0x0f0f090f0f0f090c0f0f0f0f0c0f0a0d0e170c0c0d170f0f1f0c0d0c1f0f0c0f0c0c090f0f1f0d17,
    0x010f0f0c17171f090d0f0f0f0c0d0f1f0d1f0c090f0f0d0f170d170c090a0c0d]) (n := 45)
  decide +kernel

/-- 51 leaves below this path. -/
theorem tile1243 : Checked
    (route [6, 4, 0, 6, 2, 8, 4, 7, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0b0f17090f17090c170f091f1f090b080a0d0f0f080f1717080d170f08090b0f1f1f090d0b0e0d09,
    0x0f0c080a0d0f0f270f0e0f0a0c0d0e0d0f17170d0d1717170c0d171717081f090b171708170b2f09,
    0x010f170d1f170f17090c0f170917171f090d0c081f0f]) (n := 45)
  decide +kernel

/-- 52 leaves below this path. -/
theorem tile1273 : Checked
    (route [5, 8, 11, 6, 7, 2, 8, 0, 1, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x2717090c0b0f0f0c0f0f0c0c0f0f0b1f0c0817170c17170c08091717090f0b0f2717090a0c0b0c0e,
    0x1717080a0c270f0c0c091717170c171f0c0e0a171f170c0a0c0b2f1717170c0a081f17170c080927,
    0x01171f1f0c0a0f170b0c0f1f0a270c1f0c080f1717080a17]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
