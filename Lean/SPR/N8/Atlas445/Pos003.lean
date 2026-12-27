import SPR.N8.Atlas445.Route

/-!
# Kernel checks of 692 closed cells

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
theorem tilePos0148 : Checked
    (route true [7, 11, 9, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos0704 : Checked
    (route true [13, 5, 9, 4, 0, 8, 10, 11, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f0b0f170b170f17080b0c080d0a2717170b0817170b0a092f2f2717270a0c0e3f09080f2f080b0b,
    0x0f0b171f0b1f170f090b0c081f1f0b270f17080b171f0b0f1f0b0e0c080d170f091f0f1f080b080f,
    0x0117]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos0995 : Checked
    (route true [2, 1, 7, 4, 5, 3, 7, 8, 9, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012727091f2f09171f092f1f1f09090b1727090a0c0b]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos1305 : Checked
    (route true [1, 9, 12, 6, 4, 8, 10, 11, 13, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f082f0b3f2727091f2f080b0e0a1f271f080a0d0c3f2f2f370a0c1f080a1f0d082f1f1f08080b,
    0x01371f1f17080a1f0d2f0b0e]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos1353 : Checked
    (route true [0, 3, 9, 11, 13, 0, 5, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f0a]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1708 : Checked
    (route true [7, 5, 8, 10, 11, 7, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1727080a1f0b1f2f08271f0b2f090a2f1f2708090c0e]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1948 : Checked
    (route true [2, 10, 13, 11, 5, 0, 8, 2, 10, 11, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f0f0a1f0b2717091f0b1f2f080e0c082f170b1f2f081f0b1727081f0b370e0c080d273f1f0b0809,
    0x0127170b]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2223 : Checked
    (route true [4, 9, 6, 5, 10, 8, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f0b37172f080e172f0f17080a091f371717080a090e081f1709172f08172f2f270808090e080b09,
    0x012f]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2240 : Checked
    (route true [11, 9, 1, 10, 11, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f17080f0b1709]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2404 : Checked
    (route true [7, 3, 8, 11, 3, 7, 12, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f2f080a1f09]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos2501 : Checked
    (route true [10, 1, 7, 2, 13, 11, 0, 12, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f17080a170f080e1f0f080f09170e0c1f171708080f0f080917170817090a1f1f080e2f1f090c0d,
    0x011f0f0f08081f09]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos2520 : Checked
    (route true [7, 12, 10, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x37270a1f1709091f1f09171f08370a3f0e272f090d0b1f27082f09090837171708090c271f090e0a,
    0x011f2f083f3709091f1f2708083f2709090b171f090e1737090c]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2728 : Checked
    (route true [13, 12, 3, 8, 9, 11, 0, 12, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0f0f080b27090f080a1f1708172f092f0c0b1f0f082f0f090f0f09080b09271f1f090e0f080a0c,
    0x011727090f0f082f0a0b1f0f0f08080f1f08170f09080b09]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos2805 : Checked
    (route true [3, 9, 1, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e0f08270f090c0f090f080817172f082f09083f0927271f0908172708090c1f17091f092709080d,
    0x01170f0f0f0e0827092f0f0f080e2f090d082709271717081f091f1709270e0d080f1708090c270f]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos2869 : Checked
    (route true [8, 5, 13, 3, 8, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f271f081f0e0a09170c]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos3063 : Checked
    (route true [8, 4, 6, 12, 3, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x081f171f08090a17271f17080a090c1f271f17080a2f0c090e1f17082f0b1f17082f08370c0e0b0d,
    0x012f171708082f170f08270c0a0e1717080b1717]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos3069 : Checked
    (route true [10, 7, 2, 4, 6, 5, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2717080a272f0a2f1f090a1f1f081f1f080a0c2f17170a092f0c0e09172f0927370a172f090e090d,
    0x012f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos3113 : Checked
    (route true [5, 2, 8, 11, 13, 2, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x091f1f093f0a1f1f092f0a090c271708272708091f1f090a2f170a08172f0937270a370a090c0e0b,
    0x013f1f091f27090e2708171709270a3f170a]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos3329 : Checked
    (route true [5, 9, 12, 10, 11, 9, 1, 7, 6, 11, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1,
      6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080b0f173f2f083f2f080c0d170a09372f0a080f173f2f080d170a093f080b0c0d170a090f3f0908,
    0x010f170f173f3f0c2f080d170a09372f0a080f173f2f080d170a093f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3401 : Checked
    (route true [12, 9, 12, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3661 : Checked
    (route true [0, 5, 9, 12, 10, 4, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f3f09]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3712 : Checked
    (route true [5, 3, 11, 9, 1, 7, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f27081717090a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4008 : Checked
    (route true [3, 4, 9, 1, 7, 3, 11, 1, 9, 7, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f080b0f172f0d092f082f080f3f170a2f08092f080b0c0d170a093f080d170a3f2f08270d2f080d,
    0x01170f170f172f0d092f082f080f3f170a092f08]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4190 : Checked
    (route true [2, 11, 6, 5, 10, 1, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f270a2f2f0a2717080a0b270f08081f0e2f1f0a2717082f0a0b09]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4230 : Checked
    (route true [0, 5, 9, 11, 5, 3, 1, 7, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f09273f090c2f080d0f2f370a0d0b172f2f0a2f0b27080d09]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos4241 : Checked
    (route true [8, 5, 7, 9, 11, 5, 10, 1, 7, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f37092f0a171f272f08091727090a0d172709270a0c0b]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos4870 : Checked
    (route true [8, 3, 6, 4, 12, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1708170f080a0b090f2f090c0a080f1f091717170a090a0f2f0a2727370a2f0e090a081f1f080c0d,
    0x011717270809171f091f1f0a090a2f171717080a091f0c27270a1f170817]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos4956 : Checked
    (route true [3, 5, 7, 2, 5, 1, 6, 7, 5, 4, 3, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f081727172f0d091f080d093f1f08172f172f0d2f0b172f0d0a0927080d090c2f08]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos5592 : Checked
    (route true [7, 12, 3, 1, 2, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09271709080f1708090c1f171708080f27080f1f08170a080b0f2708090f17081717080837090c0a,
    0x01170f090f17080f0f080a08270f09170f0a1f0f090f17080a0e080b0f170f090809170f]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos5922 : Checked
    (route true [4, 0, 12, 10, 1, 2, 4, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x013f3f171708370a0b270c09370e]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6031 : Checked
    (route true [3, 7, 1, 9, 4, 5, 10, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0b1f17081727080b0e0c37170a1f0b1f2f082f0b2f270b0a0e3f27092f0b37370b271f080a0e0c0d,
    0x013f170a1f0b171f08270b271f0b0a0e2f27092f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos6095 : Checked
    (route true [12, 10, 8, 2, 11, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0a09270b17170a1f0b0e170f080f08170b2f0f081f0b17170b080a0f0f08170b27170f080b0a0e0c,
    0x01170f08271f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos6156 : Checked
    (route true [2, 0, 11, 13, 9, 5, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01271f0b]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6495 : Checked
    (route true [4, 6, 5, 10, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x270a2717081727090a2717080c0b1f270a0e272717080a1f0e08271f2f0a0b1f0c3708370e0d090a,
    0x01171f270b1f08270e092717081f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6635 : Checked
    (route true [9, 4, 1, 3, 12, 7, 2, 4, 13, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x370b2727171f080a0c272f0a2f0b0e271f1f0a270b0c092f1f1f080a1f270a090d273f27090d0b08,
    0x0127270927092f1f27080a27270a090d]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos6927 : Checked
    (route true [9, 4, 12, 1, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x01170f1f09091727080b1f170b2f0f0f090a3f0b0908]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
