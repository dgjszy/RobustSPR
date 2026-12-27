import SPR.N8.Atlas566.Route

/-!
# Kernel checks for 978 leaves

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

/-- 5 leaves below this path. -/
theorem tile0012 : Checked
    (route [4, 1, 10, 9, 6, 8, 0, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0a0f0c170b0f0c]) (n := 45)
  decide +kernel

/-- 66 leaves below this path. -/
theorem tile0064 : Checked
    (route [3, 6, 8, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0b0c09080f0f17090d171f0f0e170c0e171f170e170c0e09170b081f0c170b0c0f0f0c0d170f0c0c,
    0x0f0c0f0f1717090d170b0e0f0c08170b0f170f0f0c09080f0b170f0c170e0f0b0c0e0f0d0f0a0d0f,
    0x0f0d0f0a0f0a0d17170f0f0f0c0f0b081f1f0f0d0f0a0d09080f0d0f0a0d0f0f0f170c0f0b080d0f,
    0x010f170f0d0d170f170f0d08]) (n := 45)
  decide +kernel

/-- 42 leaves below this path. -/
theorem tile0107 : Checked
    (route [13, 3, 12, 4, 8, 7, 11, 13, 8, 10, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0b0f0f0c1f0f0c0a0f0f0a0f0c09170c0f17170c0e0f08170c0f0f08170b0f080f0c090f0c0b0a0d,
    0x0f0c0f0f0f0f0f09080d0d0f0c0a170f0c0f0f0c09170c0f0f0c0f080f0c0f0f0c0f080f0c090f0c,
    0x01170f0c]) (n := 45)
  decide +kernel

/-- 29 leaves below this path. -/
theorem tile0129 : Checked
    (route [9, 8, 4, 12, 11, 13, 3, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x090f0c270f0f0c170b0f170c090c0f0f0c17090b17170f0c0e0f0c170b0c0e0d0f0f0c17090f0c08,
    0x01170f0c0f1f17090d170f0c0f080c0e2717]) (n := 45)
  decide +kernel

/-- 23 leaves below this path. -/
theorem tile0173 : Checked
    (route [1, 7, 13, 11, 2, 3, 1, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x171f0f0d0a0f170d0f0c0c170f0f0a0c090a0f0f170f0c0a17090a0b170c1f0f0d0f0a0d1f0f0c0b,
    0x010f170c0f0b]) (n := 45)
  decide +kernel

/-- 58 leaves below this path. -/
theorem tile0247 : Checked
    (route [6, 5, 3, 4, 11, 12, 0, 1, 11, 10, 2, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0f0a090f170b1717170a0b0c1f0f0f0f0c0b0c091f0f0f0b0c170d1f0f0f080c170d090a0b090c,
    0x0f09170d0a0f170b1f1717080b0c0f170b1f17170a0b0c091717091f0f0f0b090c170d0a0b0f1f0a,
    0x010f0f090f170f090c0f1709170d0a0b1f1717090f170d0f0f0f0d0c090a0b090f0f090f]) (n := 45)
  decide +kernel

/-- 9 leaves below this path. -/
theorem tile0319 : Checked
    (route [12, 4, 12, 10, 11, 1, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0117171f1f37080a171f171f0c0e0a09080d]) (n := 45)
  decide +kernel

/-- 11 leaves below this path. -/
theorem tile0321 : Checked
    (route [5, 2, 4, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x011f17170f0c090f0c08170a170d0f0d0f0a0f0d0f0d]) (n := 45)
  decide +kernel

/-- 42 leaves below this path. -/
theorem tile0324 : Checked
    (route [1, 5, 6, 10, 13, 12, 2, 4, 0, 8, 3, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c1f170c170f0c170f0c08170f0c1f170c0a090d1f0c0e081f170b170c0f17170c0e08170c0b170c,
    0x0c170f0c080d170f08170c0f0f08170c09170f08170c170f08170c090a0d171f170c0e0c17170a0f,
    0x010f0f0f]) (n := 45)
  decide +kernel

/-- 23 leaves below this path. -/
theorem tile0388 : Checked
    (route [13, 5, 13, 12, 4, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0a0f0f0c090f0f0b170c0f0f0f08170a0d0f0c0f0f09080a170c0f0f0b0f0f0a0f0c0a170c090b,
    0x010f0f0c170f]) (n := 45)
  decide +kernel

/-- 35 leaves below this path. -/
theorem tile0389 : Checked
    (route [12, 13, 12, 4, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f171f0c0d08170f080c0a0b0d0f0f0c170f0c0a171f081f0c0f0f0f0c170f0c080d170c0a0b090e,
    0x011f0f0c1f0f0c0917170f0f080c1f1f0f0c0c0a0f0f0f0c08170f080c0f]) (n := 45)
  decide +kernel

/-- 4 leaves below this path. -/
theorem tile0439 : Checked
    (route [5, 3, 11, 6, 8, 9, 2, 3, 8, 10, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0117170c170a170c]) (n := 45)
  decide +kernel

/-- 87 leaves below this path. -/
theorem tile0440 : Checked
    (route [0, 12, 3, 11, 6, 8, 9, 2, 3, 8, 10, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c1f0f171709080f0d0a0f270a0f1f0f0d0d0f0d0a0c0b0927271f0a17170a09170c270b0e170c0c,
    0x0d1f0f0a0f0a0d0b0c0e0f170f0d0a1f0f0d0a0f0f170c08170f0b0f0d0f0a0d0f170f0d0d0f0d0a,
    0x0d0f0d0a0e08170f0f0a0f0a0d0f0f0f170d080d0f170f09080f0d0f0a0f0d0f0a0d0f0f0f170c08,
    0x0d0f0f0c0f0c0b170f0c0f0d0a0f170f0a0d0f170f0d0f0d0d170c0c0f1f0c1f0f0a0d0b0f0f0f0d,
    0x010f0f0f0c0c1f0f0a0d0f0f0c0f]) (n := 45)
  decide +kernel

/-- 24 leaves below this path. -/
theorem tile0497 : Checked
    (route [11, 9, 11, 6, 3, 0, 1, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x090c17172717081717080b0a1f090c0b171f170d1709170b0c0f0f0b0f090f0b17170d1f090c0a0d,
    0x011f17172f0c0a1f]) (n := 45)
  decide +kernel

/-- 63 leaves below this path. -/
theorem tile0519 : Checked
    (route [11, 10, 1, 12, 4, 3, 9, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c081f0d0a0b0f1f080f0a0d0c1f2f0f0d0b1f270a0f0f0c0f0f0c0f0f0c080a1f0d0b0c090e0d,
    0x0e170f0c1f0f0f0a0c170d17170f0c170d0b080e090f1708171f08170d0b1717080f17170c0a0f0f,
    0x17170f170c0f0f0c090b0d0a080d171f0a0f170c17170c170f0d170f0c080a0b0f0f0f0a080f0a0d,
    0x010f1f0f170c]) (n := 45)
  decide +kernel

/-- 80 leaves below this path. -/
theorem tile0590 : Checked
    (route [11, 1, 2, 6, 7, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0d17170f0c170e0d1f0c0d09080f0f0d171708170c0d0a0b0f170d1f0d170f0c170c270f0c080d0c,
    0x0e0c0d17170f0c0d0a0b09080f0f0d1f0f0f0f08170c0d090f170e0c0d0f0f0d170f0e0f0c0d0f0f,
    0x0f0f08170c0d0f0a170c0d0f0f0d0f0f0e0f0c0d0f1f0d0a0f170d170f0f08170c170f0c0e0d0f17,
    0x010f0f0f0c0d17170c0f0f0f08170c0d17170c0e0f0f080a09170f0f170e0b0f0a090c0d0f0f0d0f]) (n := 45)
  decide +kernel

/-- 62 leaves below this path. -/
theorem tile0715 : Checked
    (route [1, 9, 4, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0e0c0e17170f0917080d170c1f0f0c1f1f0b1f0c170f0c091f170c080d272717170c0c0e0c0e0a0b,
    0x170f0c0d0f0f0c0c270f0c170d0f0f0c0c090e080f1f0f080d0f0c1f271f0c27080d1f1f0f0f0c0c,
    0x0f0c17170a0f0c0f170f0a0b0f0c0d0f0f0c0c1f170d170c0f0f0c0c090e0f0f0a170d1f170d0f0c,
    0x011f1f0d]) (n := 45)
  decide +kernel

/-- 49 leaves below this path. -/
theorem tile0937 : Checked
    (route [13, 10, 3, 1, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0f0f0d0a0f0f0d0f0a0a170f0f0d0a09170f0a0f0f0a090b080c171f0f170d0a17270c0b1f0d0a09,
    0x0f0d0a270b090f0f0f0c170d0a1f0f0d170d0f0a0a1f170f0d0f0a0a091f0f091f170d0f0a0a0b0f,
    0x010f0f0d170f0f0a090a17170a0f0d0b0f1f]) (n := 45)
  decide +kernel

/-- 70 leaves below this path. -/
theorem tile0967 : Checked
    (route [7, 4, 2, 3, 8, 1, 7, 4, 11, 2]) := by
  apply checked (s := stream [
    0x170c0f0f0d1f170f0e0d0c0e0a171709171f0a1f0a0c0f0f0a0b17271f0a170e170b170d0c0e0d09,
    0x0d0f0b0c0d0e171f0a171f0a0917170c0f0f0a0d0f170a0b081f0f170c0f170a090a0e170f0e0b1f,
    0x0f17090c0d080f171f0c170a0e0a0f17170c080f0f09171f091f0e170b0c0d0f170f0f090c170e17,
    0x010f0f0a170d17170f0f090d0e0c17170d1f0c0f]) (n := 45)
  decide +kernel

/-- 45 leaves below this path. -/
theorem tile1079 : Checked
    (route [2, 5, 8, 6, 9, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0d081717080f0d0f0c0c0e0b371f0c170b2f170c0d1f17091f0c170d1f0b170d270d08270f0c0c0b,
    0x1f170f0c170c08170d0f0d170c1f0d1f0f0d1f0c170f0c0d0f170f090c17171709080f0a0c170d17,
    0x010f1f0c0f0d170d170c]) (n := 45)
  decide +kernel

/-- 33 leaves below this path. -/
theorem tile1140 : Checked
    (route [4, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170c081f0f0c0c0e0d0e271f0d0f0c0f0f081709270b170c170b0f0c2f1717090d170f0c0c0d0e09,
    0x012f170d2727170c08170c270f0c0b1f0b0f0c17170d17170c1f]) (n := 45)
  decide +kernel

/-- 48 leaves below this path. -/
theorem tile1166 : Checked
    (route [1, 11, 3, 10, 12, 0, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x1f1f08171708090f0f0d1f17170c0b080f0f0d17170c08090c0a0e0b171708170a0f0d0f0a0d0c0d,
    0x270c171717080c170d0a0b171717080c1f17170f0c0f0f09170c170f0c080b0e0a1f1f1f17090b0c,
    0x010f0f170f171709080c0d0d17170c1f]) (n := 45)
  decide +kernel

/-- 59 leaves below this path. -/
theorem tile1169 : Checked
    (route [3, 7, 8, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x0d1737091f0d170d0f1717090e0f0d0f0c0c0d170f0c171708170c271f08170c090d171f0d0c0d0a,
    0x0b090e170c0c27271f082f1f09270b092f0c0d270c0d1f0f170f1708090d1717171f09080d170c0c,
    0x010f0f1717090d0d2f170d170b17370c170d170b09170d0d370f0f0f0c0d1f0d1f170e170c1f]) (n := 45)
  decide +kernel

/-- 11 leaves below this path. -/
theorem tile1314 : Checked
    (route [13, 0, 1, 7, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x011f0f0f0817091717171717080e09170c0d0a0e0f0c]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
