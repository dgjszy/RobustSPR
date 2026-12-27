import SPR.N8.Atlas445.Pos116

/-!
# Kernel checks of 798 closed cells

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

/-- 62 leaves below the indicated path. -/
theorem tilePos0088 : Checked
    (route true [2, 11, 5, 1, 0, 9, 4, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3,
      1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0124 : Checked
    (route true [8, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos0706 : Checked
    (route true [11, 0, 8, 10, 11, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f17080a0f0f081f0a09271f1709170b080b0e0d27370b1f09271f0b27091f170b2f370b0e0d0b0a,
    0x0f0f08270a172708090e271f0f0b2709080b0f0f080f0f080b17170b0a271f0b092f0f0b0b0f170b,
    0x010f0f0b0f0f080a0f0f0a09]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos0716 : Checked
    (route true [2, 0, 8, 10, 4, 0, 12, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x083f092f27090e0b1f1f082f09270f17080b2f0a171708091f1f083f090c1f1708171708090e0b0d,
    0x01271f09272f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0718 : Checked
    (route true [12, 9, 0, 8, 10, 4, 0, 12, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x171f08091f1f090c1f1f090e1f27170b080f1f0f090809171f080f2708090c171f08171f08090e0b,
    0x011f1f08]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos0917 : Checked
    (route true [12, 8, 9, 3, 0, 11, 9, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x090e1f170a0f170a092717091717090a171708170a0908270f081f0f080a170f08170f080a090e0c,
    0x010f0f090f0f090a27170a0f0f090a080f0f081f0a0f0f0a]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos1005 : Checked
    (route true [2, 3, 8, 7, 0, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f2f1717090c0e]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos1025 : Checked
    (route true [10, 11, 5, 9, 3, 8, 0, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0a1f090a0f0f08170a2f0e271f092f0f0f081f0a0b170f080e0d0c1f17090a2f2f17090c170a0908,
    0x083f0a170f080e0c0f0f08170a170f080e1f17090f0f090a1717090e0c0d2717082f0a092f170927,
    0x0127170a170f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos1066 : Checked
    (route true [0, 4, 12, 9, 8, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0f08090e0d1f1f092f2f09170f081f0f08090e0d0a0b0f0f09370a1727083709270f0827090a0b09,
    0x01171709370a2f2f090f1f083f09170f0817]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1507 : Checked
    (route true [11, 12, 0, 8, 3, 9, 13, 4, 5, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01172f1f0a08170b1717170808270b270927171708081737080b0a0e]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos1608 : Checked
    (route true [8, 6, 2, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f08273f3f0c090b270e]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos2192 : Checked
    (route true [2, 10, 1, 11, 5, 0, 9, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x271708080a17093f271708083f0f0f080f0e080b170f0837170f08080b0a1f090c170f09270e080d,
    0x011f0f0f080f0e081f0f0f080f0e081f170f08080a0c1709170f0e081f0f0f08170e0827]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos2624 : Checked
    (route true [8, 9, 13, 4, 12, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x271f0f0808090e0c272f2f2f1f08080a093f2f080e272727170808270e27271708080b2f0e090c0d,
    0x0f08080f17080b0917270f082f0e090e2f1f1f09170f080f08170e080f1f081f0f080f0e080b0917,
    0x012f1717]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos2627 : Checked
    (route true [1, 7, 2, 13, 11, 12, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013717271f0a080c17090f17081727270a0817090c0b]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2655 : Checked
    (route true [6, 4, 7, 5, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f1f0a09]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos2767 : Checked
    (route true [12, 3, 0, 9, 11, 6, 12, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0c1f17083f1f0e1f17093f270e080b091f17080f17080f17082f0e0b090a2f171f082f0a090c0e,
    0x0117170a270f0f080e1f3f170a080b091f0f08270f1f080b090a172f172f080b09171f270809]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos2832 : Checked
    (route true [7, 5, 3, 8, 2, 11, 7, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f091f09271f091f091f1f090c0e]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3351 : Checked
    (route true [8, 7, 10, 4, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3525 : Checked
    (route true [0, 5, 9, 12, 3, 4, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7,
      4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f3f09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3614 : Checked
    (route true [13, 11, 7, 10, 2, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3780 : Checked
    (route true [2, 12, 10, 11, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos4220 : Checked
    (route true [2, 13, 4, 12, 10, 8, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f0a37272f090b0927271f0a0b1f2f091f1f09370a0b0908]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4362 : Checked
    (route true [5, 0, 1, 3, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0937092f2f0b2f2f0a2f0e081f1f1f2f080d080b171f081f0b090a171f0927171708090a1f0e0e0c,
    0x01271f27080a1f0b2f091717081f0b2f090e2f2f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4392 : Checked
    (route true [5, 3, 1, 0, 2, 4, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f08270b1f170a09081f27090c0a2717083f092f0b272f090c170f08270b1f1f0a09171f090c0a0e,
    0x011f170a0f2708091717090c370b170f092f0b1f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos4483 : Checked
    (route true [0, 4, 7, 2, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f09171709171f080917170a170f0a09171f091f1709090e0d0b1f2708171f08171f08090b0a09,
    0x010f17091727081f1f09091f172709090d0b272737090b0a]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4788 : Checked
    (route true [7, 5, 1, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27082709171f080b0e1f0f09270f090a2727081717080a171f08171f080a0b0f0f081f0a090e0a0c,
    0x012f0f090f0f0a370b17090a1f27081f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4944 : Checked
    (route true [1, 13, 2, 4, 12, 10, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f2f1f0817080c0f0f08170a0f0f081f0a27092717081f0a1708080c0b270f270f0a0b27080c0a0d,
    0x012f170f170827090b0c270a]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos4960 : Checked
    (route true [3, 5, 7, 9, 5, 1, 6, 7, 5, 4, 3, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0d092f081f08092f270927081f08172f172f0d172f0d0c370b172f0d370b0a090d2f081f08090c,
    0x012f1f081f082f17172f0d370b172f0d370b]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5111 : Checked
    (route true [11, 10, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d2f08170a090f173f0d2f08170a090c3f080b0d170a090f2709080d170a173f2f082f0d2f08090d,
    0x01170f170f173f0d2f08170a090f173f0d2f08170a090c37080f173f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5668 : Checked
    (route true [8, 9, 11, 6, 12, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f080f17090a1f0f0f080f0f080a090c0d0f0f08170b170f17080f0f080f0b0f0f080e0d090c0b,
    0x011717170a09]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos5810 : Checked
    (route true [13, 2, 4, 12, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0d1717090f0f0817090a170f0f080f0f08090f0f090c0e170f0f090f0f08090f0f090c0e0a0d0b,
    0x010f1f080f17080a0f17090f0f09]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos5986 : Checked
    (route true [13, 10, 11, 13, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x0127171f08273f170a090d0c170a]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos6303 : Checked
    (route true [10, 7, 9, 4, 6, 12, 3, 0, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x013f1f2f1f08091f2f1f08090a1f1f0a0c1f1f1f0a091f0c0d2f1f080e09]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos6421 : Checked
    (route true [3, 12, 7, 9, 4, 6, 5, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x013f2f0c271f080e172708272f090c270b2f2f091f0b271f082f0b0c0e09]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6469 : Checked
    (route true [8, 5, 3, 7, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0c0b08091f27081727091f27090b1f1f08370a27270a270b0b08090a271f2f0b3737370a0b0a090c,
    0x011f172f091f0b1727370a092f3f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos6779 : Checked
    (route true [5, 3, 9, 7, 11, 13, 5, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x080c0f27080f17080f17080b0e170f0b0a270f1f080b17170b0a0f17092717090b372f0b0a080c09,
    0x010f1f091f17080a0f0f0a270a080f170b0f1f090a17170a2717080a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
