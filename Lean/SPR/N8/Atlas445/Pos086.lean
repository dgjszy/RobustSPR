import SPR.N8.Atlas445.Pos080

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

/-- 40 leaves below the indicated path. -/
theorem tilePos0366 : Checked
    (route true [0, 3, 11, 9, 13, 5, 8, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0817080b0c172f17080f080b170c0e0d2f17082f0f080c170f08170c0e272717080b1727090e0d0a,
    0x011f270927171708090b1f0f081f1f0917080b0c171717090f080b1f0c0e2717082717080b27271f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0659 : Checked
    (route true [0, 10, 7, 2, 10, 1, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos0707 : Checked
    (route true [7, 8, 10, 11, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0a09271f0b171f08090e0d370b1f170a17170809170f0a1f09171708170f080a0e0d2f170b0b0a0c,
    0x012f170a270b27170a0a3f0b0f0f08170a3f0b1727080f0f08090e0f0f0a1f0b170f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos0882 : Checked
    (route true [5, 8, 3, 4, 9, 0, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x2f1f080e2f1f082f091f17080c3f0e0a37270a1f17082f0a093f0c271f17080b1f0c0a2717080e08,
    0x0127170f080b1f2f0b0a371f0a37080d273f0b2717080a091f2f090c]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0907 : Checked
    (route true [2, 8, 3, 0, 4, 9, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x2717090a1f1f092f2f090a271f0f08090c0e2727091f17080a1717090f17090a3f081f0e0e2f0c0d,
    0x01271f09]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos1053 : Checked
    (route true [10, 9, 5, 11, 2, 8, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01272f09371f0a092f0f0908]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1206 : Checked
    (route true [12, 0, 4, 9, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1216 : Checked
    (route true [8, 5, 0, 1, 9, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos1326 : Checked
    (route true [12, 0, 8, 10, 2, 13, 11, 5, 7, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080b0a0e1f2f0827170e1f0908171f0827090b1f1f081f091f2f2f0c080b0a170f081f09270e0e0c,
    0x01271f1717080c1f0a170908270b27271f08082f0e0f170827090b1717081f0927171708170e]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos1650 : Checked
    (route true [5, 10, 9, 8, 11, 0, 5, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f27092f0a2717081f17081f090b3f0d3f082f1f091f080a2f1f1f0927080b0c0e]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos1651 : Checked
    (route true [12, 10, 9, 8, 11, 0, 5, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f08082f2717080e1f2f08092f1709080b3f17082f1f090b0a372717081f0e091f1f0917080a0c0e,
    0x01272717081f092f1f0927081f0f080a0c0e2f1f0837091f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos1961 : Checked
    (route true [4, 5, 10, 7, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x170b172f091f1f2f37080d1f0b0d092f273f0908270b270c272727090d2f271f080d0e270b090a08,
    0x012f172f0809]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos2019 : Checked
    (route true [9, 13, 11, 5, 0, 1, 3, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e0f080f0e0c1727080f080f17090e0f1f1708090f08170e0c0d270f0f080f0e081709170f0e0809,
    0x011f170f0809270f080e1f0f]) (n := 100)
  decide +kernel

/-- 59 leaves below the indicated path. -/
theorem tilePos2310 : Checked
    (route true [3, 1, 5, 0, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f090f0f0f0f0f0909080d0a0f0f0f0f09090d0f0f0f0f09090d0a0c08090809090d0d09080a0c,
    0x0d0a08080b0d08080f170f0f081f0f0f0f0f0f1f090909090d080d08090f0f090f1f270f0f0f0f0f,
    0x0117270f2f170f0f0f0f0f08080d0f0f0f0f080f0f0f080f27090f0f0f0f08080d0c0a0d0c08]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos2491 : Checked
    (route true [0, 2, 11, 0, 13, 5, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f092709270c3f0d1f08270e]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos2553 : Checked
    (route true [11, 3, 0, 12, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1709170a0e0c0d0b1f0f082f0e09170f0908270f0f0e0b17090f080a17170f090c0f090f08170a0e,
    0x170a170f090e0c0d170f080f0e0f1709170a170f090e0c2727090f0f080e271708170a17081f0f08,
    0x01170f0a170a1708170f090f0e270f08]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos2754 : Checked
    (route true [5, 3, 7, 11, 9, 6, 5, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f270a1f0e2f272f0809270c2f2f09270c0a2f1f270809270c0e09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3300 : Checked
    (route true [8, 7, 6, 11, 3, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3399 : Checked
    (route true [12, 9, 1, 7, 11, 10, 5, 9, 12, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5,
      5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos3648 : Checked
    (route true [0, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f2f082f0a270a09]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3650 : Checked
    (route true [5, 3, 4, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f2f081717090a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos3697 : Checked
    (route true [2, 1, 7, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117172f0d1717092f0d0b172f0d1717092f0d0b0c27080d]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos3940 : Checked
    (route true [3, 9, 0, 1, 9, 5, 1, 6, 4, 10, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x0b170a090f2f0f0f0f09090f0f0f09090c2f0d08270f0f0f09090f0f0f09090c270d080b170a090c,
    0x010f2f0f0f0f09090f0f0f09090c2f0d08270f0f0f09090f0f0f09090c270d08]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4709 : Checked
    (route true [12, 10, 1, 9, 4, 0, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f080a0e1f0f090f17080a271f0a1709272f0b0a0c17270817092f0f090a2f27091f17090a0c0e08,
    0x010f1708270a1f1f0b17]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos5047 : Checked
    (route true [12, 3, 4, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x37080b0f173f3f0c2f080d170a093f080f173f2f080d170a0937080b0c0d170a093f270a080d170a,
    0x01170f170f173f3f0c2f080d170a093f080f173f2f080d170a09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5088 : Checked
    (route true [8, 7, 3, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5559 : Checked
    (route true [10, 8, 7, 2, 13, 4, 5, 0, 3, 1, 9, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0817080f0f090a0f0f08170a0f080e0f0f08170f0a170f0908091717090f080a1f27090f080e0c0d,
    0x01170f0a1708370f17082f08090c0f0f]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos5671 : Checked
    (route true [1, 9, 4, 13, 12, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1708090c0d0f0f081f17080927272708090f0f081f0f08080f0f080f0f081f0f08080b0a090d080b,
    0x0f17081709171f0817090a0d2f1f0f0809080f170817090f0f080f0f0f08080a0f0f0809172f080f,
    0x010f0f080f27080a]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos6023 : Checked
    (route true [7, 1, 9, 5, 4, 3, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x012f2f27090c]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos6039 : Checked
    (route true [7, 10, 1, 9, 11, 5, 10, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0a0d171f08270b2717081f1708090e271f080a27170a2f0b1f0a2f2708272f08092f1f080a0e0d0c,
    0x01271f0b2f0a3f270b3f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos6078 : Checked
    (route true [12, 7, 10, 1, 2, 4, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x1f27081727080b1717083f27090b0a0e171f080f17080b1717082f27090b0a2f1f081f2f080b0e0c,
    0x011717090f0f082f0908172f090b1717091f1f090837171f082709080b0a]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos6241 : Checked
    (route true [0, 3, 1, 4, 6, 5, 3, 9, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f270b2f370b2f0e3f0a2f170a080c1f2f0b0d2f0e2f17080a]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos6351 : Checked
    (route true [12, 10, 7, 1, 9, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x17270a27272f080a0b1f270a2f1f27090a0b0e091f1f2727080a090d080a2f17271727080a090a0c,
    0x01172f2f08092f0d27171f0a2f172f090a0b271727090b0d091f2f0a]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6364 : Checked
    (route true [2, 13, 4, 12, 0, 3, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f1f0a1f0e0b272f0937170a2f170a0c272f09271f080c2f0e0d0b092f17081f17082f0a370e0b08,
    0x012f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos6614 : Checked
    (route true [0, 10, 1, 2, 4, 6, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01172f170809171f090a17172f09091f080f1f092f0c0a0c1f1f0a0d270e]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos6684 : Checked
    (route true [13, 5, 10, 0, 1, 9, 4, 13, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01171f0f080a2f170b2f1f1f0a1f2f0a0b171f0a080e0a0c]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos6950 : Checked
    (route true [11, 5, 3, 0, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x010f27170f0f08090a1f1f0f0a0a0f0f080b0e0c]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
