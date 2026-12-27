import SPR.N8.Atlas445.Pos026

/-!
# Kernel checks of 781 closed cells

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
theorem tilePos0132 : Checked
    (route true [9, 5, 0, 4, 2, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0171 : Checked
    (route true [12, 0, 4, 2, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5,
      4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1167 : Checked
    (route true [12, 0, 1, 11, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1221 : Checked
    (route true [9, 11, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f08170a0f0f09170f0f0f0f17090f0f0f0f0f09090d0f0f0f0f09090d0c080a0909090d080d0809,
    0x010f170f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos1352 : Checked
    (route true [2, 11, 13, 0, 5, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f0a0b2708172f090c270f080e1f1f0f090b2f0a1f08171f090c370e0d2f27081f0e1709090b3708,
    0x011f1f0917081f0c1f0e272708170e09171709271709]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos1409 : Checked
    (route true [7, 2, 10, 11, 13, 7, 5, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x013f27091727080c2f3709270c0d3f0e272708270909]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos1488 : Checked
    (route true [8, 7, 3, 9, 13, 4, 5, 0, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e0c1f0f081f093f27090e1f270917091f0f080b1f081f170e170917080a1f1709170e17080e0c0d,
    0x081f0a17080e1f0f0e1709270817170e0b27081f17091f0f080b1f0917080a1f0f081f091f0e1f08,
    0x011f0f081709270b1f0f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos1905 : Checked
    (route true [7, 1, 2, 10, 11, 5, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f17081f0a2f09270b2f170b270a1f2f082f0a0e1f0b2f1f082f0a270b0d0c]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos2607 : Checked
    (route true [9, 13, 4, 5, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0f1f080a2f090f1f0827271709080a1f2f090e0c1f1f091f0e08370d1727082709270d2f080b09,
    0x01272f3f082f0e09270d]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos2992 : Checked
    (route true [3, 6, 2, 4, 7, 5, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08080a271f2f08082f2f3f0a08171f08090a0c270f0909083727091f092f1f2f080a17170809080d,
    0x013717091709171f081f1f27]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3276 : Checked
    (route true [0, 5, 6, 11, 10, 7, 5, 5, 2, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f27092f09]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3321 : Checked
    (route true [5, 10, 4, 9, 1, 7, 6, 11, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f3f2f081717090a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos3763 : Checked
    (route true [2, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717092f0d172f0d1717092f0d0b0c27080d]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4122 : Checked
    (route true [2, 13, 4, 5, 7, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17081f1f080b2f0c1f0e172f09081f27091f0a3f082f0e272708270e271f08081f17081f080d0b09,
    0x011f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos4181 : Checked
    (route true [8, 7, 9, 4, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f27083f0b1f0d0a]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4321 : Checked
    (route true [1, 3, 9, 13, 4, 5, 0, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27080e1f27081f27080a270e0c081f2f082f0b37270b1f0e0c272f091f27090a2f2f0a0c3f0e080d,
    0x012f3f0a2f0b271f092717090a1f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4480 : Checked
    (route true [0, 9, 3, 8, 11, 0, 2, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080e1f27092f1f080a2f0e0c3f270a171708270a091f170a1f17082f0a090d2f271f0a090c270e0d,
    0x0127170a270f0a093f1f0a170f081f0a090d1f17]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos4533 : Checked
    (route true [9, 12, 3, 13, 2, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x271f082f0a270c08373f0a0d0b171f09270a1f1709270a081f27082f2f08082f0a0b090e172f090c,
    0x01271f1f08272f080b0e270c27270a1f2f09]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos4546 : Checked
    (route true [11, 0, 12, 3, 1, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f270a2727080b3709171f080a]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4666 : Checked
    (route true [7, 12, 10, 8, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f09171709091f2f08370a172f08270a0908171f090c3f27092727091f1f0909080f17090c0a]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4860 : Checked
    (route true [11, 3, 5, 9, 13, 11, 12, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f0827170a0b1f0f0f080b0a171708272f0a0b170f081f27080b0a0d270f0f080b2f1f0a0a090e,
    0x012717091f1f080a]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos4943 : Checked
    (route true [8, 6, 2, 4, 12, 10, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f17081f2f090f1709270a2f17081f17081f0a090d0c0b2f0e171727170a0c0b0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5002 : Checked
    (route true [8, 7, 3, 4, 1, 9, 1, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos5186 : Checked
    (route true [4, 3, 9, 1, 7, 4, 10, 9, 1, 7, 3, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f170f3f2708090f3f2708090c3f2f083f2f080c0b0d0f08170a090d0f08170a3f270d2f080d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5288 : Checked
    (route true [8, 7, 3, 11, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos5663 : Checked
    (route true [9, 4, 6, 12, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090f0f17080817090a0f17083f090e0f17080f0f08090c0d1717091f1708271709090d1f08080b09,
    0x010f17170809170f17082708090b1717091f17092717090a0d0f1f09080f170817090f0f080f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos5704 : Checked
    (route true [12, 3, 7, 8, 2, 4, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170b17170a091717090e2f2708170f0809270f0f080b17170a090d1f17090e0a2f1f092717090a0c,
    0x010f0f08]) (n := 100)
  decide +kernel

/-- 54 leaves below the indicated path. -/
theorem tilePos5738 : Checked
    (route true [3, 8, 0, 2, 11, 5, 7, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f0809170b0f0f09270b17170b0f0f0a09080a0f0f080f0f08091f0b272f0b170f0a090a0e0c0d,
    0x0a170f09170b2f0f080f0f08090a0e0c0f0f08172f080a2f0b170f0817090f0f092f0b0a0e0f1f08,
    0x010f0f080f0f0a0a270f0f080a370b0e0f0f09170b0f0f0a0f0f0909]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos6005 : Checked
    (route true [3, 1, 2, 5, 4, 0, 6, 1, 9, 11, 5, 3, 8]) := by
  apply checked (s := stream [
    0x011f2f08]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos6022 : Checked
    (route true [0, 1, 9, 5, 4, 3, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0e0c1f3f082f1f3f082f271708080a090e0f2f080b271f1f08081f0b2f1f1f081727080b090e0c0d,
    0x012f3f2f272708080e09370b1f27081f0b1f1708370b]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6190 : Checked
    (route true [12, 6, 3, 9, 0, 11, 13, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0b270a091727091f1f0b092f270b2f170a090b1717091f17090b0a171f091f2f090b17170b0a080c,
    0x0127270b2f17080a170f0827]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos6197 : Checked
    (route true [12, 3, 9, 7, 11, 13, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x170b0a0f0f091717090b1727081f0b0a171709171f0809271f0b2f090b1f17091f2f080b0a080c09,
    0x1f2f0b0f0f0b0a081f3f0b17270b0a1f1f1f080b171f0b0a080c170f0b271f090f0f080f090b0e27,
    0x011f270b17170b0a]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos6277 : Checked
    (route true [10, 9, 0, 4, 12, 3, 9, 1, 7, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011717090f1f092f0a0c0f17080f1708170a170f090f0f080a170f08170a0e0d0c09]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos6496 : Checked
    (route true [0, 2, 11, 6, 5, 10, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f270a0b17170a372f370a090b0c27271f1f0a0b090e0f170a171f0a0b271f2f0a0b0c171f0a0e0d,
    0x011f170a]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos6587 : Checked
    (route true [8, 7, 2, 11, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0f2709171f090a270b0f1f09170b0f2709272f08270b080a0c272727270a0a0927171f090a0c0d0b,
    0x011f172709091737090a173f090f27090a0c1f1f1f0a091f1f0a0c0d]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos6645 : Checked
    (route true [8, 9, 4, 13, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f172f270837270e0c090a2f0d]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
