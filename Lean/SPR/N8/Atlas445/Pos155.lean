import SPR.N8.Atlas445.Pos149

/-!
# Kernel checks of 734 closed cells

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

/-- 6 leaves below the indicated path. -/
theorem tilePos0313 : Checked
    (route true [2, 12, 13, 1, 7, 10, 5, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0127271f27081f0c080b2f09]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos0440 : Checked
    (route true [3, 9, 11, 12, 8, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x2f0f08170f080b080c171f0b0a09271708270b1f0e1717081f0b270e1f170f090d170a0f0e08090e,
    0x012727270a0c1f0b2f170b1f170b]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos0846 : Checked
    (route true [10, 4, 9, 0, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01172f091f0a17082f17081f092f0d2f081f0a092f0f080e]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0977 : Checked
    (route true [0, 1, 5, 7, 4, 3, 1, 9, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1003 : Checked
    (route true [0, 0, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos1613 : Checked
    (route true [11, 12, 0, 3, 13, 2, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f37170e0e093f0b1f0f08170b2f0f090f08270f080b0e0a]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos1629 : Checked
    (route true [4, 12, 0, 10, 1, 13, 9, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x17080f0f080a1f170a270e0d2f0f0f08270e09172f08272f0a0c0d0b08272f1727080b1f0e090e0a,
    0x01171f1f270c1f0b08092f1f2708080e1f270a172f090c27270e0b17]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos1850 : Checked
    (route true [8, 9, 5, 6, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e1727080b0c372f082f1f1f08272f080a090e1f1f080b2737370a09170b2f1f272f0b090a0e0c0d,
    0x012f1f2727272708080a090e170b1f271f37080a091f372727080a09]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos2259 : Checked
    (route true [3, 11, 6, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2717090c0e082f09171f0e0f0b17170b0e1f1f0f0f080e0c17090f08170b272f2f0a0a0e0d080c09,
    0x010f170817271717081f27080e08090c0f2708170f08270e0817172f081f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos2564 : Checked
    (route true [4, 10, 7, 12, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09270a171f08270a0c0d0b0f1f081f0a090817170827090e1f17091709171708170a0f09083f0e0a,
    0x01370f1708170a0b17270809271f090f1708170a0f1708170a0c1f17]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos2747 : Checked
    (route true [2, 7, 12, 10, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01372f1f2708080b2f1f08272f0837090b0e3717090c]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos2765 : Checked
    (route true [10, 7, 2, 11, 6, 12, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012717082f0a37170a2f1f090e093f270a171f081f0a1f2f090e090d]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2827 : Checked
    (route true [13, 12, 9, 8, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f17370a1717081f172708090a08090e1f2f172f0908090c2f1f272f08082f270f08270c080c090b,
    0x0137]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos2950 : Checked
    (route true [4, 6, 5, 3, 0, 9, 4, 6, 12, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e1717081f170a0e2f1708271f080e0d0b081f171f08091f170a1f170a090b271708371f0a0b080a,
    0x011f1708270f0a0937371f0a090d27171f080e1f1f0a171f083f0a090d0b2f1f0827]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2963 : Checked
    (route true [0, 9, 11, 6, 12, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f081f2f090e1717090a2f170a2717170809171f090a0e0b]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos3182 : Checked
    (route true [3, 9, 0, 8, 6, 4, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f081f09272f27091f2f0d0a0d1f2f0908270e1f2f2f0a1f080d09172f0f08091f080c0d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3267 : Checked
    (route true [0, 1, 6, 11, 3, 7, 5, 5, 2, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos3272 : Checked
    (route true [8, 6, 11, 3, 7, 5, 5, 2, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f27092f082f27080b0e2f2f092f083f27080b0a3f08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3365 : Checked
    (route true [8, 7, 10, 11, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3800 : Checked
    (route true [2, 12, 10, 4, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3841 : Checked
    (route true [2, 1, 0, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012717081709]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos4083 : Checked
    (route true [10, 1, 2, 4, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17082f17080a2708091f1f1709090a2f0c0d1f27170809171f090a3f0c0f1f090d08170f081f0a0e,
    0x1f09370a27083f1f0a2717081f17080a0b09171f090c37270a1f17091f0a090f17090c0a2f0f082f,
    0x0117]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4432 : Checked
    (route true [11, 12, 8, 10, 0, 9, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1717081f0a370b170f0a1727080b0f0f0a09080a1f1f09170b1f0f081f0b2708170f081f0b090a0e,
    0x011717081709170b]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4641 : Checked
    (route true [7, 3, 1, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f170a1f0b1717093f0a370b270f091f0b090e272f081f1f091f1709090e0c271709370b2f090a0d,
    0x010f170a1717091f0b171708090e0f0f0917090c3f270b1f090a]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5054 : Checked
    (route true [0, 10, 11, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272f08270a270a09]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos5116 : Checked
    (route true [10, 4, 9, 1, 7, 10, 11, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f080b0f172f0d092f082f080f3f170a092f082f080b0c0d170a093f080d170a3f2f08270d2f080d,
    0x01170f170f172f0d092f082f080f3f170a092f08]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5188 : Checked
    (route true [4, 10, 9, 1, 7, 4, 10, 9, 1, 7, 3, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c0f0f0f09170a2f08090f0f0f09170a2f08090c0b0d0f08170a090d2f08170a3f2f082f0d2f080d,
    0x01170f170f0f0f09170a090f0f0f09170a09]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5337 : Checked
    (route true [0, 11, 3, 9, 1, 7, 3, 11, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f2f0809270a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5341 : Checked
    (route true [8, 7, 3, 11, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos5652 : Checked
    (route true [9, 4, 0, 5, 10, 1, 9, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090c0e0b0f0f081f0f0a0a17170a0817170f0f080a0f090c0f0f081f0f0f080b0f090c0f08080b09,
    0x010f0f081f080f0f081f17080a0e0f0f080f0f081727172f0e0a]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos5788 : Checked
    (route true [7, 8, 10, 6, 9, 4, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f17091f1f090a1f0f2708092727091f1709090a0d]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos6002 : Checked
    (route true [0, 6, 2, 11, 5, 3, 8]) := by
  apply checked (s := stream [
    0x080c2f27170b2f0a080b09271f0f080b0a2717081f0b271f0827081f27080b091f0f080a0d0c2f0b,
    0x012f170b2f080f0a2f270b2f0a2f0b171708170a1f2708270a1f2f09170a]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6028 : Checked
    (route true [5, 3, 0, 1, 9, 4, 5, 10, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x2708270b2f2717080b081f270b0a17270b372f2f080b091f3f090a0e1f2f0b37372f080b2f0a090c,
    0x012f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos6224 : Checked
    (route true [12, 9, 1, 3, 0, 11, 9, 12, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f1f0a2f1f0a09171f0b2f2f090a0f170b2727090a0908270f08170f080a2f2f09171709080b0e0c,
    0x011f17090f0f090a0f0f0b1717090a170f090f17080a09080f0f08170a170f08270a0b0e]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos6433 : Checked
    (route true [12, 0, 9, 4, 13, 5, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01171708270a27270b1727090a1f370b0f27090a0c0e1f37370a170b0e0b]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos6480 : Checked
    (route true [4, 1, 12, 10, 7, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f09371f0a0e090b0d08171f091f1f09091f172708090f1709171709091f270927170a090d0b080a,
    0x01171f0937171709090b2f0f17090927170a0f27081f0a090b3f1f1f090937270a17]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos6870 : Checked
    (route true [5, 10, 7, 2, 11, 13, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x09080a0f1709171709091727090f1709171709090b081f0f1708090f0f092f0f1708090b080a0c09,
    0x1f1f17080b27170a0a0c271f09170f09091f17091717090f0f08090b080f0f081f09170f0a0f0f0a,
    0x0117170f1f080b09170f0f080b0a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
