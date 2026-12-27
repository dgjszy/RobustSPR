import SPR.N8.Atlas445.Pos020

/-!
# Kernel checks of 850 closed cells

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
theorem tilePos0011 : Checked
    (route true [9, 5, 0, 4, 9, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 53 leaves below the indicated path. -/
theorem tilePos0106 : Checked
    (route true [9, 11, 5, 1, 0, 2, 4, 5, 0, 1, 9, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3,
      1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x0f090f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x010f0f0f0f0f0f0f090f0f090f0f0f09090a0c080d090f0f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0133 : Checked
    (route true [12, 0, 4, 2, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5,
      4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0207 : Checked
    (route true [8, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos0393 : Checked
    (route true [5, 1, 7, 10, 5, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f27083f2f082f0a270e0c]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos0405 : Checked
    (route true [7, 4, 9, 1, 3, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0b0e1f2f271f1f1f0b080e0c1709082f0b2f271f0c2f09170e083f090f272f1f090c0827090b0e0d,
    0x271f17170f080e170a080c08270b1f09271f0f0f0b082709170e08170f08090f1f2f170e0c081709,
    0x0117]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos0499 : Checked
    (route true [3, 13, 9, 4, 5, 0, 8, 10, 11, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f27091f2f081f0b2f1f0b2f0a370b0c082f1f0a1f0b09]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos0575 : Checked
    (route true [2, 12, 7, 1, 10, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x013f27172f0b080b27091f0f080e]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos0866 : Checked
    (route true [5, 9, 1, 10, 0, 11, 9, 7, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x171f092f0f0827090b2f2f0f080b0a0e272f092f1f0909270f090a3f1f27091f0a092f081f0e0e0c,
    0x01271f092f0f0817090b1f170b0a]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos1553 : Checked
    (route true [6, 4, 5, 7, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f172f08091f0e1f27091f1f083f0908270e0a271f270908171f270808090b]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2060 : Checked
    (route true [7, 10, 9, 13, 11, 5, 7, 2, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127370b27091f09]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos2302 : Checked
    (route true [1, 2, 6, 10, 5, 4, 13, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x013717090f0f08170a1709370b27170a1709170b1f170a1f09370b0c0d08]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos2506 : Checked
    (route true [0, 10, 1, 9, 13, 11, 0, 12, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f091f0f0e0a170f090c0f08170e1717091f27090a370c0f081f0e0d]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2708 : Checked
    (route true [10, 8, 11, 9, 0, 5, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f171f092f08270c0e273f090a2f1f2f082f0a092f0c0e1f170a2f082f1f080e3f0c0d]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos2938 : Checked
    (route true [12, 3, 7, 9, 11, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17080a371f082f0b1f17081f17080b2f1f08080a0c0e271f0a271f0a172708270b373f0b0a0e0c09,
    0x013f2f370a2f0b0c2f27]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos3017 : Checked
    (route true [10, 8, 2, 4, 0, 5, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012717081f0f080a1f171f08091727090a0c27170827082717080a1f371f0a090c0e2f3f0a0d]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos3438 : Checked
    (route true [11, 5, 9, 1, 7, 5, 9, 12, 10, 11, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10,
      5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x173f3f0b3f3f0b0c2f080d170a09370f0a080f173f3f0b2f083f3f0b2f080c0d170a093f2f0a080b,
    0x010f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos3486 : Checked
    (route true [4, 5, 9, 1, 7, 5, 9, 12, 10, 4, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5,
      9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17373f0b373f0b0c2f080d170a09370f0a080f173f3f0b2f083f3f0b2f080c0d170a09372f0a080b,
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3539 : Checked
    (route true [8, 7, 5, 9, 12, 10, 4, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1,
      6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3918 : Checked
    (route true [8, 10, 1, 9, 4, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos4069 : Checked
    (route true [0, 3, 8, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f17082f1f0937090a1717091f270a1f090a0f0f0917270f080a17270a090a0d0c]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos4248 : Checked
    (route true [4, 12, 10, 8, 7, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f372f0a09172f09171f092f270a0b09081f172f0909171f091f2f082f0a09080a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4271 : Checked
    (route true [12, 11, 5, 1, 3, 7, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4290 : Checked
    (route true [7, 10, 1, 2, 4, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080f0f080a091f37090c0d1717090e271708170f08092f1f0a27170909171f090c0d1f17080e0a,
    0x0127170a170f09091f17090c1f1f091f0f080a1f]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos4360 : Checked
    (route true [13, 11, 5, 7, 10, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080a0f0f08171708080f17080a0b09170f081f0a1f17081f08170f080a0b0f0f0a270f0a0b090a,
    0x270f092f0a271f082f0a08271f081f0a2727091f17080a0c171f091f17080a270e080d0b1717080f,
    0x011717093f0a1f170a08]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos4377 : Checked
    (route true [6, 11, 5, 0, 8, 10, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f17080a]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4393 : Checked
    (route true [12, 3, 1, 0, 2, 4, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17081f092f0b2f17091717091f1f0809080f0f090c0a271709370b1f17091f0f0809170f090c0a0e,
    0x010f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4444 : Checked
    (route true [9, 7, 3, 8, 11, 0, 2, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f2f27090b1f270f080b0a09171f090e17170a0f1f093f0a3f0809170e0c371f270a09270d0f0e0d,
    0x011727090f1f090a171f0908]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4769 : Checked
    (route true [1, 6, 9, 4, 5, 10, 13, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f081717080a0c080d170f0a172f080f17080a08171f08370a371f0a2f17091f27080a0c080d0b,
    0x01270f090f1708270a08371f0a271f0a]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5084 : Checked
    (route true [4, 10, 9, 1, 7, 11, 10, 1, 9, 1, 7, 3, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080f3f1708170a090f172f0d1f08170a090c37080b0d170a093f080d170a17372f08092f0d2f080d,
    0x01170f170f17370d1f08170a090f17370d2708170a090c37]) (n := 100)
  decide +kernel

/-- 66 leaves below the indicated path. -/
theorem tilePos5234 : Checked
    (route true [7, 10, 9, 1, 9, 1, 0, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0a0d090c080f0f3f0f0a0d090f0f1f1f080f0a0d090c0f0f0f09090f2f0f0a090c080b0f0a090c,
    0x0f0f09090c080b0f0a090f0f0f170f0a0f0a0d090f0f170f0a0f0a0d090c0f0f0f09090f0f0f0f09,
    0x0f0a0f0a0d090c0f0f0f09090f0f0f09090c080f0f0f090f0a090f1f0f0a0f0a090c0f0f0f09090f,
    0x010f0f1f0f0a0f0a090f0f17]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos5555 : Checked
    (route true [6, 4, 5, 0, 3, 1, 9, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f171f090d1f17170c090b170f080f08170f080f080b1f17080f080a09]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos5713 : Checked
    (route true [11, 5, 3, 0, 8, 2, 11, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0f0f0a0f1708170a080b0f0f080f17080b090a1f171f08081f1f0a091717080f0f0817090b0a0e,
    0x01170f0a170f090f0f080a08171f170e080b170f0a0f0f080b090f0f0827]) (n := 100)
  decide +kernel

/-- 55 leaves below the indicated path. -/
theorem tilePos5861 : Checked
    (route true [5, 10, 13, 7, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e0c171f0a272f08270a171708170a2f091f0f0f090f0f0a080c172f080a0f0f080f0a090b0e0c0a,
    0x0a080c0a0f0f081f0a090f0f0a0f0f080f0f080a0f0f0f080a0f17081f0f0a0a080d0c0f0f0a090b,
    0x010f0f0a0f0f0a270f0f090b0a0f0f080f0f17080a0c0f0f080f0f0a170f]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos6154 : Checked
    (route true [8, 11, 6, 9, 5, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01271f172f0b2f0a1f0c091f0d0b3f1f0c0a170e]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos6951 : Checked
    (route true [6, 4, 12, 3, 0, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0a0f0f0f080a0e0d0c0b090f0f09170a0f0f08170f0f080a0f0f080f0f080a0f0f0a0e0d0c0b080a,
    0x0f080a1f0e0c0b0f0f0a0f0f08170a0f0f080f090f0f080a0d0c0f0f080f0f0a170b0f0f080f0f0a,
    0x170b0f0f080f0f080f0f080f090a170f0f080a080c0f0f080b090f0f0a170f08170a0c170f080f0f,
    0x0117270a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
