import SPR.N8.Atlas445.Pos180

/-!
# Kernel checks of 799 closed cells

The reverse path locates each subtree. Each byte gives a pass count
and a split along i, b, δ, J, H, X or z. The low bits 111 request the
empty-box comparison. The rules and their coverage are in Bounds445.
-/

namespace SPR.N8.Atlas445

open Bounds445

set_option Elab.async false
set_option maxRecDepth 5000

-- The kernel executes at most 170 passes below each indicated path.
set_option maxHeartbeats 100000000

/-- 1 leaves below the indicated path. -/
theorem tilePos0072 : Checked
    (route true [8, 0, 9, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0214 : Checked
    (route true [7, 2, 4, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3,
      2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 59 leaves below the indicated path. -/
theorem tilePos0220 : Checked
    (route true [2, 11, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3,
      2, 1]) := by
  apply checked (s := stream [
    0x0f0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0c0d0908,
    0x0f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0f0f0f0f0f09090f0f0f09090a0f0f0f09090f,
    0x010f0f0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080f0f0f0f0f0909]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos0484 : Checked
    (route true [7, 5, 8, 10, 4, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f27082f0a09370b272708370b2f0c0c1f1f08370b1f0e370c0e2f2f08270c3f0b37370b2f0c0e0a,
    0x011f17082f0b1f27080a]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos0537 : Checked
    (route true [2, 8, 7, 6, 12, 4, 3, 2, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0127170f081f0c270e0b]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos0820 : Checked
    (route true [2, 7, 1, 6, 5, 7, 4, 9, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1717090f090b1f0c270d0f0f092f1f1f09090a1f1f170b0b091f1f090c2f272f0f0b0b090d0b1f08,
    0x011f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos0854 : Checked
    (route true [7, 8, 10, 11, 9, 0, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x080b270a091f0e0c372717080c270e0a171f093f092f1708082717080a1f1f1f09090c1f0e2f0a0d,
    0x0127170a2f2f091f0a0b272f0b1f0a09171f090e2f0f082f0a1f1f0f]) (n := 100)
  decide +kernel

/-- 49 leaves below the indicated path. -/
theorem tilePos1027 : Checked
    (route true [3, 11, 12, 9, 3, 8, 0, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x08090c0f0f0a27091717090e0f0f0817091f0f090a1f17090e0c0d2f1f090a1f3f0f090c170a0908,
    0x0a0f0f08090f0f09170f080a1f17090e0c0d27170a2f090a1f170a1f0a090f170817091717080f17,
    0x010f170a1f0f080f0f08090f0f090e0c0f0f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos1071 : Checked
    (route true [2, 8, 10, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01372f09]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos1435 : Checked
    (route true [9, 10, 13, 11, 7, 12, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f090f270827091f1f090e1f2709370e0c2f1f1f0909171f080e1f27090c0d081f2f270927090809,
    0x011f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos1496 : Checked
    (route true [12, 7, 3, 9, 13, 4, 12, 0, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080b090f0f0e170f080b17080a1f170b270e2f0f0e0a17080e0c0f0f080f0f080f0f080e0c0f0909,
    0x0117170a1f090f0f08170b0f080e170f0e1f0f0e0d1f0b1f0f0e170f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1800 : Checked
    (route true [7, 3, 1, 11, 9, 6, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f2f08172f082f371f091f2f090c080e0d]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1840 : Checked
    (route true [5, 8, 7, 10, 2, 5, 6, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01272f2708372f0b090e271f090a272f092727370b090e272f0b0a0c]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos1938 : Checked
    (route true [7, 1, 2, 10, 11, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x013f3f1f09170b0c]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1963 : Checked
    (route true [9, 11, 5, 10, 7, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f0f2f2727080d0d080f1f2f0e173f27080d081f0b0d09]) (n := 100)
  decide +kernel

/-- 58 leaves below the indicated path. -/
theorem tilePos2045 : Checked
    (route true [7, 3, 9, 13, 11, 5, 0, 2, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f080e1f0f0e1f0f080f0e0b0f08272f0f0e0b0a170f090e0c0d1f0f080f0e170f0817081f0e0d09,
    0x0f0e0a0f08270f080e0c170f091f0e0f08270f0f080e17080b170f0e1f170e0b0f080a170f090f0e,
    0x010f0f0927090f081f170e0f080b270f08170e0f080a0f0f080f091f0a0e170f091f0e1f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2065 : Checked
    (route true [10, 9, 13, 11, 12, 7, 2, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x17090f090f170827091717080e0f0f08270a37091f17080e0f170827090f0f080e0c0d0f17080908,
    0x011f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos2654 : Checked
    (route true [9, 13, 11, 0, 5, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f27080a270d2f272f17090827270908270d0a09]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos2741 : Checked
    (route true [7, 3, 12, 8, 9, 11, 7, 12, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117170a1f092f1f091f090f27082f0a0c0e]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2913 : Checked
    (route true [11, 7, 12, 10, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f0a0f1f0b0f17080a080f0f08091f0f17080b0f090a]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3357 : Checked
    (route true [0, 10, 11, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f08270a09]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3628 : Checked
    (route true [3, 11, 9, 1, 7, 10, 4, 1, 9, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f17370d2f08170a093f080f3f2f080937080b0c0d170a093f2f0a080d170a173f270d2f08090d,
    0x01170f170f17370d2f08170a093f080f3f2f08093708]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3830 : Checked
    (route true [12, 5, 3, 8, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos3887 : Checked
    (route true [10, 11, 9, 7, 1, 11, 3, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d092f080b2f080f3f092f080f172f0d092f080b2f080c0d170a093f080d170a0f2f09270d2f080d,
    0x01170f170f3f092f080f172f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4196 : Checked
    (route true [9, 11, 13, 5, 10, 1, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0a171f0a0b272f0a2f2f0a2f080b0d1f1f0a27270a0b091f2f0a1f1708171f080a0b3f3f0a0908,
    0x012f]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos4466 : Checked
    (route true [4, 7, 9, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f2708171f090a09171f08171f080a0c17170a270f081f0f080a090e1f171717080a090d0b0a0908,
    0x090f1709271f0a0908172708172f080a0d0b0a090f171f080a1727091717170a090f27090d171f0a,
    0x0137172709271f0a2717170a]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4549 : Checked
    (route true [7, 5, 10, 1, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09271f092f370a0b2f2709082727090d2737370a0e1f0d2f08090e1f271f17080b270a37090e0a0c,
    0x011f1f2f0a1f08171f0a09271f090d0e270f0a270817090a271f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4789 : Checked
    (route true [12, 1, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17090a0c270f090f0f0a0f090a0f0f0f08081f0b1f0917170a1f0f091f0f090a080f1708090a0c08,
    0x010f0f0f090a0f0f080f091f1f0a]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos4897 : Checked
    (route true [9, 12, 3, 1, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a080c1f09080b0c1f09170f0f0f08080e0f0f080f0a0f0e1f2f0a0b0f080f0f0f0f080808090c08,
    0x17080a27090c270f17080a1f170f09081f1f0a0f090a170f080f0f080a1f090e0c0d081f1f271f2f,
    0x0137170f1f080a0f170a0f17081f0b0f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5065 : Checked
    (route true [0, 4, 3, 1, 9, 1, 7, 3, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f27270809]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos5450 : Checked
    (route true [8, 7, 5, 4, 2, 7, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a1f2f091717090a08171f170a091727090f2f090a080d0c0b1f171708270a0f2709270a0c0b0a,
    0x011f2709171f0b372f0a1f1f0a080d0f17091727]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos5619 : Checked
    (route true [0, 12, 3, 1, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f0f08170a3f080f0f0a170f09080f0f0f08270a08171f0e080d0b1f0f17080f090b27080c0a09,
    0x17170a27080e0f0f08170f0f0817170808090e17171f08090c0b0f2708170f09081f0f09170f0908,
    0x011717170809]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos5909 : Checked
    (route true [2, 6, 10, 11, 13, 5, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x2f170b170a0c09272f090d0e270b2f2f09170a2f2727092708370b0e2717080a371f0b1f0a0d0c08,
    0x01272f1f0b270a27]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6169 : Checked
    (route true [2, 7, 5, 3, 1, 11, 6, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f17081f17080b3f0a37270a0e2f1f082727080b2f271f080b082f27090a2717080e0c]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6432 : Checked
    (route true [5, 0, 9, 4, 13, 5, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f08270a272f2708092f2f0b0a3f3f0a0c0e2717081f1708170a2f0b1f1708270b2f17080a0c0e0b,
    0x012f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6705 : Checked
    (route true [2, 7, 13, 4, 2, 12, 10, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x17270909170f091f0a1f17080f1708170a092727080f0f091f0a1f0f0f0809170f090a08090d0c0b,
    0x0117]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
