import SPR.N8.Atlas445.Pos019

/-!
# Kernel checks of 785 closed cells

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

/-- 83 leaves below the indicated path. -/
theorem tilePos0010 : Checked
    (route true [2, 5, 0, 4, 9, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 53 leaves below the indicated path. -/
theorem tilePos0093 : Checked
    (route true [2, 4, 5, 1, 0, 2, 11, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3,
      1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x0f090f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x010f0f0f0f0f0f0f090f0f090f0f0f09090a0c080d090f0f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0113 : Checked
    (route true [12, 1, 0, 9, 4, 5, 0, 1, 9, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0121 : Checked
    (route true [12, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos0312 : Checked
    (route true [5, 13, 1, 7, 10, 5, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f1f171708080b2f0a2f092717080c]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos0378 : Checked
    (route true [9, 8, 7, 3, 11, 13, 9, 12, 8, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x080b2f1708370b1f170f080b0c0e273708370b1f1708172f080b0c2f1f171f080b09270f080c0e0d,
    0x011f271f0b092f27080c172f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos0399 : Checked
    (route true [13, 9, 4, 12, 8, 7, 10, 5, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x091f270b0a2f270b2f2f270b080c092f271f08270a0e2717082f1f080b172f0b0d1f2f090a0c080b,
    0x0137170c270a27370b2f0a093f270c270a082f273f0c]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos0417 : Checked
    (route true [11, 5, 7, 1, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f2708170a37270b0b2709170f0827171708080b2709270e0e1f370b0a]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos1363 : Checked
    (route true [10, 2, 11, 13, 7, 5, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f09270e27091f170827092f0c270e27171f080b1f0c1f0e0d1f2f080908]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos2238 : Checked
    (route true [7, 5, 4, 9, 1, 10, 11, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f17170f0f170808170b0c0e081709170b]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2282 : Checked
    (route true [6, 11, 5, 0, 8, 2, 10, 4, 5, 0, 8, 6, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x013f271f09081727080f1708090a171f2f0808371f09090b]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos2414 : Checked
    (route true [7, 5, 3, 8, 11, 10, 7, 12, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f370a0f17080f090a1f0f092f1f080a0e2f1f0f090a1f1f0a17090a0c]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2458 : Checked
    (route true [13, 12, 10, 8, 2, 11, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f370a1f08270d271f0927090a2f3f0a27270a09370d2f08371f092f0a2f0d1f080a0c]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos2826 : Checked
    (route true [10, 6, 12, 9, 8, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08090d27170e1717081708270f080e082727091f1708270c2f0e080d0a0917271f270a08270c090c,
    0x012727080f17091f172f08270e0908271f171f081f0e]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos2863 : Checked
    (route true [5, 3, 1, 11, 12, 6, 3, 8, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f172f08092f0c0e37272f0e1f2708370e0d2f1f1f08080b092f27080c1f27272f080a092f0c0e08,
    0x012f0f2708091f1f090b37270b0c]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos2890 : Checked
    (route true [1, 9, 4, 0, 12, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080d1f0f0f0f08080c270a0f090f0f0e080f0f080f0a1f170f0e080f0f080a0c1709170f0e080d0b,
    0x010f1708170a1708270f0a17170f08080f0f080a0c0f090f0f0e]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos3188 : Checked
    (route true [2, 13, 4, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f081f0a170f09093f1f0b1f1f09270a2f0f080f0a090e172f080c0d2717082f0b3f0a2f090b]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos3410 : Checked
    (route true [4, 5, 9, 1, 7, 5, 9, 12, 3, 4, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5,
      5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f0b2f083f3f0b2f080c0d170a090f3709080f173f370b2f083f3f0b2f080c0d170a090f3709080b,
    0x010f173f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3530 : Checked
    (route true [8, 7, 5, 9, 12, 3, 4, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6,
      7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos3760 : Checked
    (route true [0, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f2f37080f272f08090c2f0a2f2f080b270a0909]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3901 : Checked
    (route true [8, 11, 10, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3982 : Checked
    (route true [12, 5, 2, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4058 : Checked
    (route true [8, 7, 4, 1, 10, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4282 : Checked
    (route true [12, 1, 10, 7, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f270a270b2f090a2f37092709272f09370b1f170f090a0937270a1f2f0a0b17170a1f0b09080a0c,
    0x012f]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos4334 : Checked
    (route true [1, 9, 13, 4, 12, 0, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x081717092f0e172f082f090c083f1f0b171f081f0b1f1f090e171709172f080a171f080e0c080d0b,
    0x0137170a0f0f08170a37170a0c081f1f08370a1f1709370a171f08270a0c080d172f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4347 : Checked
    (route true [2, 13, 11, 5, 7, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0a37170a081f170a0f0f080a2717091717080a080d3f0f0f080a2f0b0b0f0f081f0a1f170a0b09,
    0x010f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4417 : Checked
    (route true [4, 12, 10, 8, 0, 2, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a0908171709170f09092f170a170f0a09080a27170a1f081f0f08370a091f170a2f2709090a0e,
    0x0137170a1f0f0a091717091f170a0b170f090f27]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4743 : Checked
    (route true [12, 3, 8, 9, 4, 0, 5, 10, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x091f1f080a0e1f1f0817270809370f0f08090a1727091f1f080a0c271f081f17080a1f1f080c0e08,
    0x010f17081709170f090a1717091f1f080a0c1f1f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5017 : Checked
    (route true [3, 4, 9, 1, 7, 10, 11, 1, 9, 1, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f082f080b0f3f2f08170a093708172f0d2f082f080b0c0d170a093f080d170a3f2f082f0d2f080d,
    0x01170f170f172f0d170a093708172f0d]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5118 : Checked
    (route true [10, 11, 9, 1, 7, 10, 11, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f082f080b0f3f092f082f080f3f170a092f082f080b0c0d170a093f080d170a3f2f08270d2f080d,
    0x01170f170f3f092f0827080f3f170a09]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos5499 : Checked
    (route true [11, 5, 9, 3, 7, 1, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f090a0c0d080f1f0817170f0808170f0f080f0e082f1f0f0808170f080e0c0d1f09080b1f0f0809,
    0x01170f0f090a0f0f08170f080a0f0f0f08080f17080a1f09171f1708080f09171708]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos5500 : Checked
    (route true [12, 9, 3, 7, 1, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717081f080f170f0f0808080b170f08091f170817081f0f0f081708080b1f0f08090c]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos5802 : Checked
    (route true [4, 0, 5, 8, 10, 6, 9, 11, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f1f080f0f080e080f0f0a1717090e2f0f0f080a1f2f0a0e080d0b1f170a170f0a17170a0b08090a,
    0x0f0908090f1708271709080b1f17090f0f08170a08170f09170f080e1f27091717080e080d0f0f0a,
    0x011f27081f0f0e081f1f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos6000 : Checked
    (route true [9, 10, 11, 12, 7, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012f2f2f1f2f090d0c272f2f090c09170b08]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos6900 : Checked
    (route true [4, 13, 9, 5, 10, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x010f0f0a271f0b17170a1717081f2f0f0f080a090b0e0a09]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos6922 : Checked
    (route true [5, 1, 10, 0, 9, 11, 5, 1, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x170f08090f0f09080a0e17172708091f37091f2f081f1f0909080a172f091f3f09271708080a0e0c,
    0x011f171f0909370f170809172f0a271f0909080a17170f080937]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
