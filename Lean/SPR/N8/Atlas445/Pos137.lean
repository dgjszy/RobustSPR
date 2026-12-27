import SPR.N8.Atlas445.Pos131

/-!
# Kernel checks of 768 closed cells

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
theorem tilePos0013 : Checked
    (route true [7, 4, 9, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos0152 : Checked
    (route true [2, 4, 5, 1, 0, 2, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos0739 : Checked
    (route true [9, 5, 11, 0, 1, 2, 5, 1, 4, 0, 1, 0, 5, 1, 3, 1, 5, 0, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0d0c0809,
    0x010f0f0f0f0f090f0f0f0f090f0f090f0f0f09090a0c0d080a0d0f0f0f0f0f090f17090f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos1081 : Checked
    (route true [13, 11, 5, 3, 9, 13, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0127170b0f0b]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos1399 : Checked
    (route true [1, 3, 11, 13, 0, 5, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x27170817090e1f17082f1717080817090a2717081f1708270817090a0c2717080e0d270f08270d08,
    0x01271f081f1f081717080b1f090a170f081f093f27081f0e1f090a0c]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1559 : Checked
    (route true [7, 2, 10, 13, 4, 5, 7, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1727081f0e0c270927270a2f0b2f3f0a2f091f27080e0c0d3f09]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos1576 : Checked
    (route true [4, 12, 0, 3, 13, 2, 4, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f080c08090b3727092f08271f082f2f09090b0a3f2f1f17080b170e09271f171708090b1f080a0e,
    0x013f270e2f270b3f0a092f270c2f0e2717081f0e0d08272f2f27]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1753 : Checked
    (route true [10, 2, 11, 6, 0, 5, 8, 10, 11, 7, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9,
      1]) := by
  apply checked (s := stream [
    0x2f17091727080c1f1709270c0e2f170909082f1f09170937270a1727080c2f2f090e2f170909080d,
    0x013f0f09]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos1826 : Checked
    (route true [9, 6, 10, 7, 5, 4, 9, 1, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127271f0908172f0809]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos1949 : Checked
    (route true [9, 10, 13, 11, 5, 0, 8, 2, 10, 11, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f371f0e0c1f0b08271f091f3708370e172708270a270b2f0e0c080d1f2f1f0b0809]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos2134 : Checked
    (route true [5, 8, 10, 13, 4, 5, 0, 9, 1, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e090e1717090f0e1717080917081f17081f0f0e170f0e090c0f0f08080b170f090f0e0f080e0a0c,
    0x08170b0f080f0f081f0b0f080e0a0f0f08270f0e0c17170e0f0f0e081717080b09170f0b170f0b0f,
    0x01170f0f0808170f080f080e170f]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos2218 : Checked
    (route true [6, 5, 0, 11, 2, 6, 5, 10, 8, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x270b170f080e0d080c0b170f1708090f17090f080c1f1f0b1f08170f081f17090b172f09080c0b0a,
    0x0b09372727170e0b090c172f080f1709170a27370a0b09271717080e172f080b0f1f090f0f080e0f,
    0x011f0f0a0f0f08270f0a]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos2511 : Checked
    (route true [1, 0, 2, 13, 11, 7, 12, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f1f0927270a1f0e2f090b]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2658 : Checked
    (route true [9, 13, 4, 7, 5, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f1f080a1f0e1f2f1f090a092f272f08081f17270808090b]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos2868 : Checked
    (route true [1, 5, 13, 3, 8, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e081f1f1f090a171f0f080a080d2f172708270b0e2f372f0809082f2f081f1708080d0b2f1f080c,
    0x01272f08371f171f08090e370c0a2f2f2f3f0a0a]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2919 : Checked
    (route true [4, 6, 12, 3, 0, 9, 4, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0909271f081f2f08370e090b37370a271f080e081f1f270809271f08271f0a090b2f272f090b080a,
    0x0127272f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos2958 : Checked
    (route true [12, 3, 7, 9, 4, 6, 12, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f0a1f0f0b17170b0a0c170f0b0f170b0a0f0f0817090f17080b170f0f080b0f0f08090a0c0e09,
    0x011f1708170f0f080a1f0b0c170f0f080a2f0b27370817170f0f080b090a0c0e]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3225 : Checked
    (route true [12, 3, 9, 8, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3416 : Checked
    (route true [2, 12, 10, 4, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos3521 : Checked
    (route true [0, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f2f082f0a270a09]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos3588 : Checked
    (route true [1, 0, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f17172f092f08092f0f090a1f171f0809170f080f090a0b0d]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos3682 : Checked
    (route true [11, 5, 9, 1, 7, 5, 9, 12, 10, 11, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5,
      5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f173f3f0c2f080d170a093f080f173f3f0b3f3f0b0c2f080d170a093f080b]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3747 : Checked
    (route true [2, 1, 7, 3, 11, 1, 9, 1, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f2f0b0d]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4655 : Checked
    (route true [1, 2, 11, 0, 12, 3, 8, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0837170a170f09270a080d1f0f0a270f093f0a08171f08170a171f080f0a1727081f0a0e080d0b,
    0x011f17090f170817]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5001 : Checked
    (route true [11, 9, 1, 7, 3, 4, 1, 9, 1, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b2f083f2f0b2f080c0d170a0937080d170a3f2f080d170f17370d170a2f08092f080d170a370d0b,
    0x01170f173f2f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5447 : Checked
    (route true [9, 3, 8, 0, 5, 4, 2, 7, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x271f0a0908371f1f090b2737090a0e2f17082737090a2717080d171709171f090a0f1f09080e0d0c,
    0x011f1f082f0a1f2f0a0d2f1f0a27170a091f1f091717090a]) (n := 100)
  decide +kernel

/-- 50 leaves below the indicated path. -/
theorem tilePos5502 : Checked
    (route true [3, 0, 1, 2, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17081f1708170a1f0e0b0937081f0f090e1717091f09270e0f080c171f0917090f082f0c170e0a0d,
    0x1727091f0a171709170a270e1708170f09170e0f08170f080e1717090f0e0c0f0f090f0e0a0d0b2f,
    0x01171f1f0f08090b172717080b09170f090a1708]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5742 : Checked
    (route true [7, 9, 11, 5, 7, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170f1f080a270b0c270f0f090a2f0b171f091717090f2708090a0c0d1f0f0f0a0f090a09170f090b,
    0x01170f0f090a]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos5815 : Checked
    (route true [13, 2, 11, 12, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0a0f0f0a0a2f0f090f0f080f0a0a0b]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos5979 : Checked
    (route true [0, 10, 2, 4, 0, 5, 1, 9, 6, 10, 11, 13, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01371f17081f0a0c2f27081f0b2f1f082f0b0c0e2f2f1f080c3727270b093f2f0a0c0e0d]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos6220 : Checked
    (route true [7, 4, 9, 12, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0d2f2f0a0a2f270a1f2f081f1f0909081f37090d370c1f270a3f1f2f080a081f2f080d270c0a090b,
    0x01372f0a3f270a27270a0a091f172708091f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos6261 : Checked
    (route true [2, 7, 6, 4, 13, 12, 3, 9, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01171f0917091f170b0b]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos6315 : Checked
    (route true [4, 6, 12, 10, 0, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f2f1f1f0a1f082f0d0b270e091f272f270a0b2f08090a]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos6612 : Checked
    (route true [9, 13, 4, 12, 7, 3, 1, 2, 4, 6, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f0e0b082f1f17080a270b1f0e2727082f2f0a1f0e0c2f0b09271f08270c272f092f0b370e09080d,
    0x0127271f080c1f0e2f1f0b091f0b1f270a2f1f1708270b0c270e092f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos6628 : Checked
    (route true [13, 3, 12, 0, 2, 4, 13, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01273f0f0a272f0a370b2f1708082f17090f090a0c0e]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6913 : Checked
    (route true [12, 3, 1, 0, 2, 11, 5, 1, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f080f0f080b0a0e0f0f09170b1717090f0f090f0f0909080a171709170b0f170b1f0f08090a0e0c,
    0x011727090f0f090f17080b0a0f0f080f0f08090f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
