import SPR.N8.Atlas445.Pos096

/-!
# Kernel checks of 759 closed cells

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
theorem tilePos0031 : Checked
    (route true [2, 11, 5, 1, 0, 9, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3,
      1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos0339 : Checked
    (route true [10, 11, 13, 12, 2, 8, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x172f081f3f0b0c0d17370b0a090e1f172f0f080b0e1f0f08171f0f090f080b0e0c271f1f090b0a08,
    0x011f1f0827370837270b0c2727082717080c0d1f1f0f080b2f1f0c0d0a17170b170f17080b0c]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0383 : Checked
    (route true [0, 6, 12, 10, 13, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x270b0f0a1709170f0b0b0f2f0e1f2f0b170a0f090b0f08271708271f090f090b17080d0c0f0f0b0a,
    0x01170f08]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos0890 : Checked
    (route true [2, 7, 5, 8, 3, 11, 9, 0, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f1f0b270a2f2f0b270a2717082f0a0e0c]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos0959 : Checked
    (route true [1, 9, 6, 11, 12, 3, 9, 13, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x010f171708170b0c170b]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos1208 : Checked
    (route true [11, 9, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0f0f0f090f0f0f09090a0d0809]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1277 : Checked
    (route true [7, 3, 2, 13, 4, 12, 8, 10, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0c0d2f2f0e270b372f0b0a1f2708270b1f2f080a2f1f27080b0e0c2f1f092f0b272f081f0e0c0d09,
    0x012f2f0a1f0e2f2f0a170e0c2f27082f]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos1410 : Checked
    (route true [9, 10, 11, 13, 7, 5, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011727091f37092f0c2f0e083f1f27082f090809]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos1458 : Checked
    (route true [1, 7, 10, 11, 13, 2, 12, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x17090b1727080c1f2f080e0a172708171f082f090b1f27080c1f27080e271f17090b2f0c2f0e0a0d,
    0x011f17091f271709080b2727090c372f090e0f170837]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos1632 : Checked
    (route true [12, 7, 10, 1, 13, 9, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271f091f2f0e270b371709270b0f17082f090e0c0a]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos2569 : Checked
    (route true [0, 9, 13, 4, 3, 5, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x370e0927272727080b090a271f0a0e371f08172f090a2f0e0c2f271f083f0a0927270a0c2f0e0d0b,
    0x012f37270a09270e27372727080b]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2699 : Checked
    (route true [6, 11, 12, 10, 8, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012727270a0a]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos2809 : Checked
    (route true [7, 12, 10, 9, 1, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f1f080c0a170f08170f080c0e0d0b0827170909172f08271709270e370f0e2f090b081f1709090c,
    0x011f0f09271f0e1f090f1f082f0e2f090a170f0f080f0e082f09272f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos2828 : Checked
    (route true [4, 7, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f0f1f0809271f270808171f08171f082709082f1f1709080d0b2f0c0a1f1f0927171709080a09]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos3001 : Checked
    (route true [6, 5, 3, 2, 8, 4, 0, 12, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090b17170827091f17082f090b0d0a1f17082f17080e372f080b1f1f0827082727082f080b0a080c,
    0x01272f0a370b373f0a08271f08172708092727080b2717082f091f170837]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos3082 : Checked
    (route true [12, 3, 7, 2, 4, 6, 12, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080a0c170f081f0f080a0e1f0f0a1f0f090f0f090a0c170f090f1f080a1717090f1f080a0c0e09,
    0x01170f080f0f080a270f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos3092 : Checked
    (route true [11, 13, 12, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f080f0b170f0a17170a0b0a172708170b0f0f080f0a0f0f081f0a0b0a09]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos3148 : Checked
    (route true [11, 0, 12, 3, 1, 11, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a17170f080a0b1f170f080a2f1f1f080a0b09270f0a172709370a0b0f1708170a092f170a080a,
    0x0117170f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3454 : Checked
    (route true [13, 4, 10, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3714 : Checked
    (route true [0, 5, 9, 12, 3, 11, 9, 1, 7, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f2f0a]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3806 : Checked
    (route true [0, 5, 9, 12, 3, 11, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f270a]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos3905 : Checked
    (route true [0, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b270d081f0a090f2f0f2f09370b270d081f0a090c0f2f3f08090f2f3f08090c0b2f0a09171f090a,
    0x010f0f2f0f2f0937]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos3942 : Checked
    (route true [4, 3, 7, 1, 9, 5, 1, 6, 4, 10, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0d0d170a2708090c0b0d170a170a370d0f37090f3f090c0f37090f37090c0b170a270d170a0809,
    0x0117170f17370d170a092f080f17370d090c2f080f17172f0d0d170a2f082708090f1717]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4163 : Checked
    (route true [4, 12, 7, 8, 10, 9, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a1f082f17170a092f08270e2f1f1f090a1f2f0a0c1f2717080a0d370e272f0a080b090a2717080e,
    0x01271f270927082f0d0927271708]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4528 : Checked
    (route true [2, 7, 12, 3, 8, 6, 2, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01172709171f093f0b09271f2f090b1f2709271f090b0908171f090c]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4595 : Checked
    (route true [8, 9, 11, 0, 12, 10, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0d27270a2f27082f1f080a0c3f2f0a171f092f1f080a0c0e272f0a27270a0e08273f0a3f080d0b,
    0x0117170a170f083f0a0c27270a0e2f2f0a082737]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos4781 : Checked
    (route true [7, 5, 8, 3, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f091f091f1f092709271f09372f092f37092f0b0e0d27271f0b0a0908370b0c]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos4970 : Checked
    (route true [12, 4, 3, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0f0a0a1f090f0f08170b1f270b0a170908]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4982 : Checked
    (route true [2, 1, 7, 6, 7, 5, 4, 10, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080d091f17270f080d090c092f2f1717270d0f080d09093f2f1717270d0f080d09090c0b0d2f080d,
    0x0117171f170f270f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5137 : Checked
    (route true [4, 10, 9, 1, 7, 4, 10, 1, 9, 7, 1, 3, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a090c2f080f0f0f09170a090f0f0f09170a090c27080b0d170a093f080d170a173f092f0d2f080d,
    0x01170f170f0f0f09170a090f0f0f0917]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5159 : Checked
    (route true [4, 3, 9, 1, 7, 11, 3, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a090c0f0f0f09170a090f0f0f09170a090c0b2f080d170a093f080d170a173f2f08092f0d2f080d,
    0x01170f170f0f0f09170a090f0f0f0917]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5351 : Checked
    (route true [12, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos5624 : Checked
    (route true [2, 5, 7, 10, 1, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17090f0f080f09170f090a2717090f17080a0e080d0b273f1f0a0809170f09271f09080f1f08090c,
    0x010f0f0927170908270f091f0f093f0a080d17170a0f0f08170a0f0f08170a0e08271709]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos5643 : Checked
    (route true [6, 5, 10, 8, 2, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f080a090d0b170f0a171f090f0f080a0b081f27090f0f0817090f0f090a0b170f08170a080a0c,
    0x0f0f080f0a08170f08170a27080a170f0a1f0f0a090f0f08170a170f0a091f0f0a170f0a0e170f0a,
    0x010f0f0a0f0f08170a0b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5988 : Checked
    (route true [3, 11, 5, 7, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos6422 : Checked
    (route true [10, 12, 7, 9, 4, 6, 5, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0127370a1f0c270e1717081727080b27370b0a1737092f27080a0c172709271f080a2f1f080c0e09]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos6525 : Checked
    (route true [4, 13, 1, 2, 5, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01373f0a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
