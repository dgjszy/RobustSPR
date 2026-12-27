import SPR.N8.Atlas445.Pos109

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

/-- 62 leaves below the indicated path. -/
theorem tilePos0070 : Checked
    (route true [9, 11, 5, 1, 0, 9, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3,
      1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0247 : Checked
    (route true [7, 1, 2, 4, 5, 0, 1, 5, 0, 1, 1, 0, 5, 1, 2, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos0466 : Checked
    (route true [1, 10, 11, 5, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01271f081f2f0808271f08170b1f1f082f0b2709080c371f1f08080a]) (n := 100)
  decide +kernel

/-- 57 leaves below the indicated path. -/
theorem tilePos0738 : Checked
    (route true [2, 5, 11, 0, 1, 2, 5, 1, 4, 0, 1, 0, 5, 1, 3, 1, 5, 0, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f0f0f09090f0f0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090c0d080a0d0c0809,
    0x0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0d0f0f0f0f0f0f09090f0f0f09090a,
    0x010f0f0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080f0f0f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos1455 : Checked
    (route true [12, 1, 7, 3, 11, 13, 2, 12, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x270b0c0e17171f081709081f17090b2f1f090f1f0827090b0c271709371f090b2f172f080b0c0e0a,
    0x011f1717091727080c08270b1f17091f0b37]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos1763 : Checked
    (route true [4, 12, 6, 3, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x3f2f090e172f080b1717081f17080f08170c0e2f17081f0c0b2f3f17080e1f1708170c0b0d080a09,
    0x012f1f2f080e271f27090e1f1f2f082f1717080a0e092f3f17080e270c0d0827]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1822 : Checked
    (route true [11, 8, 10, 0, 5, 4, 9, 1, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0117172f0809271708270b17081f2f090d0a]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1846 : Checked
    (route true [13, 4, 12, 0, 10, 1, 9, 5, 6, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01372f081f0b27170a1f0b1f27081f0b090a]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2084 : Checked
    (route true [7, 2, 10, 13, 11, 5, 7, 9, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012717091709]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2448 : Checked
    (route true [5, 3, 8, 2, 11, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f3f0a2708]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2548 : Checked
    (route true [0, 13, 9, 4, 3, 0, 12, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0f080b0f0e]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos2730 : Checked
    (route true [12, 10, 8, 9, 11, 0, 12, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f090a1f1709370a17080c271f08170f08170f08170e0b091717090f080a271f080f082f0a0c0e,
    0x012f2f1f0f17080b090e]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2752 : Checked
    (route true [3, 0, 11, 9, 6, 5, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f080b091f17080c0a271f0827081f0c173f090a0e172f2f0a09173f090a2f1f080c2f2f0a0e0d,
    0x012f37270a2f2709271f0a083f2f0a0d0b091f17080c372f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos2908 : Checked
    (route true [3, 8, 9, 4, 7, 5, 10, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171f080a0c1f2f08370a2727091f27080a0c0e0837270a3f270a0e1717081f0a171708270a0e080d,
    0x010f1f081f0a172708370a0e171f081f0a1717082f0a]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2922 : Checked
    (route true [5, 10, 0, 9, 4, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f083f0a1f3f091727090a0c1f2f092717080a37270a0c0e]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3693 : Checked
    (route true [12, 3, 11, 9, 1, 7, 10, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f080b0f173f0d2f08170a0937080f173f3f0c2f080d170a093f080b0c0d170a093f0f0a080d170a,
    0x01170f170f173f0d2f08170a0937080f173f3f0c2f080d170a09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3713 : Checked
    (route true [2, 12, 3, 11, 9, 1, 7, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3831 : Checked
    (route true [12, 3, 8, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos3835 : Checked
    (route true [8, 7, 5, 2, 4, 5, 7, 10, 8, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f081f371f08090a0c271f092f27083709271f08080a2f270827082f2f2f08092f2709080a0c0b0d,
    0x0127271f082f2f093f080a171709]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3891 : Checked
    (route true [5, 9, 7, 1, 4, 10, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f2f09270d]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos4131 : Checked
    (route true [10, 1, 9, 13, 4, 12, 7, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c270e081f1708270b1f270b0a1727090e171f092f17080a1f0e0c2717082717080a3f0c1f0e080d,
    0x011f270a2f0b2f27092f0b2f0e0c1f1f09171f090a271f0a]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4376 : Checked
    (route true [4, 5, 0, 8, 10, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f172f092f081f0e093f27083f2f0827270a17270908370e0b090a370e]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4914 : Checked
    (route true [11, 5, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117170927270917090a1f2f092708171f270a271f0809270d0c27080a0e]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos5028 : Checked
    (route true [5, 3, 4, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f2f0d2f082f0d2f0809]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5133 : Checked
    (route true [0, 4, 10, 1, 9, 7, 1, 3, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f0809]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos5406 : Checked
    (route true [11, 10, 1, 7, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f091f082f1f08271708092f080b2f2f3f0b2f082f080e0a]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos5686 : Checked
    (route true [5, 3, 1, 11, 13, 9, 5, 10, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b17082f0f082f090a1f370a1f17170f080a0e0b1f170a082f0f08170f080f093f0a0b27080a0c08,
    0x0a0f090a0f0f080f0f080a0f0f2708080b0f0f0a090f170f0a080f1f080a0f1708090a0c1f0f0f08,
    0x0117170a1709170f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6270 : Checked
    (route true [8, 3, 0, 4, 5, 3, 9, 1, 7, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f270b2f17080e0f2f09170e0d27172708370b090f2f090e0f27090d0c27270b270e0a]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos6332 : Checked
    (route true [5, 10, 0, 9, 11, 1, 12, 3, 7, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f2f370a09272f0a1f1f082f27080a0c1f1708271f080a2f1f081727090a0c0e09]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos6334 : Checked
    (route true [7, 9, 11, 1, 12, 3, 7, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f3f0a272709270b092f0b3f272f08272f080a3f3f0a0c09373f090b0d]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos6376 : Checked
    (route true [6, 4, 12, 7, 3, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f271708091f17082737090b1f0e0a]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6416 : Checked
    (route true [10, 7, 2, 4, 6, 5, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x270a270e172f081f0a171708270a0c1f1f083f0a0e092f2f0a2727092f0a2f1f0a0c2f270a0e090d,
    0x0137]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6476 : Checked
    (route true [5, 0, 9, 11, 1, 5, 10, 7, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0f1f09370a37370a0e0f1708170a171f090f0f090a0c1f17090f17080a171f092717080a0c0e090b,
    0x011f1f0a3f1f0a3f1f0a0e09]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6497 : Checked
    (route true [5, 7, 2, 11, 6, 5, 10, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f0e27370a2f2727080a0b273f0a1727091f1f1f08090a0b0c2f17082f2f17080a0b171f0a0c0e09,
    0x011f17270a0b270c]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos6536 : Checked
    (route true [2, 0, 11, 13, 2, 12, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0f1f090a2f17082f0a0817172f08270a090c1f0f27090b172f090a271f0a081f371f0a090c0e0d0b,
    0x370f0f090f0f080a0e171f170a090c17170f08090f0f090a170f0a082727170a090c0e17171f0809,
    0x011f37270a09]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos6809 : Checked
    (route true [1, 7, 11, 5, 9, 1, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f0f090a080c0d0b37270a0f0f0a0f0f080f1f080a0c1f2f0a172f0a1727080f0f090a080c0d0b0a,
    0x0f091717090c1f17090f17081f0a0c0d170f0a0f27080f17080a0c0f2f080f0f080a3f1f0a0f0f09,
    0x010f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
