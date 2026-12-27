import SPR.N8.Atlas445.Pos118

/-!
# Kernel checks of 807 closed cells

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
theorem tilePos0103 : Checked
    (route true [2, 4, 5, 1, 0, 2, 4, 5, 0, 1, 9, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0259 : Checked
    (route true [12, 0, 1, 1, 0, 5, 1, 2, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos0267 : Checked
    (route true [11, 5, 0, 1, 2, 4, 5, 0, 1, 5, 0, 1, 1, 0, 1, 5, 9, 11, 3, 1, 0, 5, 4, 3, 2,
      1]) := by
  apply checked (s := stream [
    0x010f0f0f0f0909080f0f0f0f0909080a]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos0815 : Checked
    (route true [4, 7, 12, 7, 2, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012f1f1f0f081f090b1f0c17171f090b37270a092717090a17082f0c0d370a0b1f3f0d09]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos0887 : Checked
    (route true [1, 3, 11, 9, 0, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x2f170a1f090f1708170a17093717080e1f27081f0a1f092f1f090e0d0c08272f170a0c271f08080a,
    0x01271708270a170f092f0a1f0f0827090e1f17081f0a2f09272709271708092f0e0e0d0c]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos1052 : Checked
    (route true [8, 3, 9, 5, 11, 2, 8, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0a2f0f170a0b080c0f1f081727090a0f1f0a172f0a091f1f091717090a080c0d270f081f3f0b0c08,
    0x010f0f17090a0f0f093f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos1085 : Checked
    (route true [0, 11, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0b0e17082f0a1f370b0f0a1f092f17170f08170a0c17090b0f082f0a0e0d0c0b0f0f0809270a1f08,
    0x012727270f082f0e0b0c2f0f0a17170b17270f08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1111 : Checked
    (route true [7, 4, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos1414 : Checked
    (route true [5, 7, 1, 3, 13, 11, 0, 12, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b0a271f081f0f08170e0f090a0e1f1708170f08093727081f0c0f0927170817090b0a1f17090e0c,
    0x011f1f083f09171f080f0f0e081709273f08]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos1988 : Checked
    (route true [8, 9, 6, 10, 12, 4, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09080c1727270e081f3f081f1f080e0d2f2f1f09372f091f2709270b0e0d08091f273f08090c0d08,
    0x011f1f091f0f170927370e1f1709090d270b083f1f1f1f09]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos1992 : Checked
    (route true [5, 4, 8, 2, 6, 5, 10, 11, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01371f091f0a170b3f272708081f270809271f2708080a270b08]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos2158 : Checked
    (route true [9, 11, 5, 8, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171f08171f0f0f080808170b1f1f1708082f0b0e09]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos2568 : Checked
    (route true [7, 2, 13, 4, 3, 5, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f08270a1f0e3f3709171f080a1f1f080e1f27082f0a1f0e0c272f08270a272f080c2f0e0d0b09,
    0x01272f17082f0a0b2f0e]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos2693 : Checked
    (route true [6, 11, 12, 3, 8, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117272f1f1f080b0a09]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos2841 : Checked
    (route true [8, 11, 2, 7, 5, 10, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x091f17090a27270a0e2f2709271f090a372f0a0e08371f1f080a3f1f1f080a270c08373f0a0e0d0b,
    0x011f1f082f0a1f1f080e1f1f082f0a3f0e083f17170809270e0d1f17]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2987 : Checked
    (route true [9, 1, 4, 0, 5, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f1f080a2f09271f0908170f0f080f090c1f080b370d]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos3229 : Checked
    (route true [0, 5, 11, 5, 10, 9, 8, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f0a272f0b0a2f2f0a09]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3543 : Checked
    (route true [0, 5, 9, 12, 3, 11, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6,
      7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f3f09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3855 : Checked
    (route true [2, 4, 10, 0, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3888 : Checked
    (route true [8, 11, 3, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 51 leaves below the indicated path. -/
theorem tilePos4407 : Checked
    (route true [5, 10, 1, 0, 2, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090f0f090a0f0f0a09080a1717091f0f080a171709080f0f08170a09170f08270a0f0f0a090a0e0c,
    0x090f0f0a0f090a0e1717090f0f090a0f0f0a09171f0b0f0f0b0a0f0f0a09081f170a1f0f0909170f,
    0x010f0f08170a17090f0f0a0f090a0f0f08170a0f0f08]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4529 : Checked
    (route true [9, 7, 12, 3, 8, 6, 2, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f090b1f0c3f2f0a2f270a0e271f0a0d270c372f2f090e272f092f2f0a0e2f0c0d0b09080f1f090c,
    0x011727091f1f0a272f090b093717]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos4590 : Checked
    (route true [2, 4, 0, 12, 10, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0c270e0d0b2717081f0a2f2709081f1f0927080d2f1f091f0a271f081f0a082f1f082f0a0d0b09,
    0x0127170a2f08270e1f2709270a271f080e37170a1f0e081f27092f08]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4653 : Checked
    (route true [9, 7, 5, 3, 8, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b091f2f081f27080a1f0c1f27092f3f0a270c0d0b1f27091717090a371f0b0b090817172708090c,
    0x01172709370b271f0a27]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos4692 : Checked
    (route true [7, 12, 8, 10, 6, 9, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01370f1f081f0b091f2f0817170909271f2f080b171f081717090b09080f2f090c0a]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5152 : Checked
    (route true [4, 3, 9, 1, 7, 4, 3, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080f0f0f09170a090f173f0d1708170a090c37080b0d170a093f080d170a173f2f082f0d2f08090d,
    0x01170f170f173f0d1708170a090f173f0d1f08170a090c3f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5286 : Checked
    (route true [8, 7, 3, 11, 9, 1, 7, 3, 11, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos5394 : Checked
    (route true [9, 13, 5, 4, 10, 8, 0, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f270a2f270917270a0d0c0b171f0a272f0a0b090f170a1f270a0b271f080d271708370b3f0d0908,
    0x01171f0a]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos5528 : Checked
    (route true [8, 0, 2, 13, 11, 5, 7, 3, 1, 9, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c0f1f081f090f270f090827090a0f1f081727082709080e271f091f1f1709080a2f27090e0c0d0b,
    0x09170f090a2f17090e0f17082709171f080e0c0d0f0f0b2f090f17081f090e1f17170908171f080e,
    0x01171f083f092f0f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos5753 : Checked
    (route true [1, 3, 11, 9, 5, 8, 0, 10, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c0d0f0f080f17080a1f0f092f0f090a0c1f0f090f0f080f090a17170817092727081f090a0c0d08,
    0x010f0f081f0f090a0f0f08170f090a0f0f080f091f170817090a]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos5869 : Checked
    (route true [2, 4, 12, 10, 0, 1, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012f2727080b3f27082f2f0b271f082f0c080b09]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos6090 : Checked
    (route true [11, 12, 0, 10, 1, 2, 11, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0117270f0a090f0f080b0f1f092f17080b0a170f0817270b093f2f17080b0a0e]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos6507 : Checked
    (route true [7, 2, 11, 6, 12, 10, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0f0a0f0f0a0b0f0f08170a0f0f080f0f080a0b0c1717091f170a0b271f082f0f0f080a0b0c0e090d,
    0x1f270a0e170f0a0f0f0a0b0f0f080f0f080b170f081f1f090b0c0e0917170a1f370a0b1f370a0e0f,
    0x011f0f0817170a0b]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos6730 : Checked
    (route true [7, 9, 4, 5, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x010f2f082717172f08090a2f1f2717270a080a090c2f17172708170c090a0d27270f2f09080d0b09]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos6741 : Checked
    (route true [12, 4, 10, 1, 0, 9, 4, 12, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x09090f17090f0f09091717080f1f080b17170a09080a1f1f0f080917170917170909171709080a0e,
    0x01372f27]) (n := 100)
  decide +kernel

/-- 55 leaves below the indicated path. -/
theorem tilePos6889 : Checked
    (route true [7, 2, 11, 13, 12, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x080a0f0f0f080a0c0f0f080f090f0f091f090a0f0f09170b0f0f090f0f090f0f0909080a0c090d0b,
    0x0f0f090a0f0f090f0f090a0c090d0f0f08170f080a0f0f080f0f090a0f0f090f17090a0c090f0f0f,
    0x010f0f0a0f0f080f0f080a0f0f080f0f080a0c090f0f0a0f0f0a0c0f0f09]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
