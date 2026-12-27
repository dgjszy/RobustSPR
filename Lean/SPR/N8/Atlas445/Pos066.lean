import SPR.N8.Atlas445.Pos060

/-!
# Kernel checks of 741 closed cells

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

/-- 29 leaves below the indicated path. -/
theorem tilePos0701 : Checked
    (route true [1, 10, 11, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x170927170917090b170f0a0f093f0b1f1f081f081f1f0a17090b0e0d080c1f0f081f0b273f0b080a,
    0x011f0f0b1f2708270b08271f0a170b1f170a]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos0702 : Checked
    (route true [2, 4, 0, 8, 10, 11, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x08090e0b2f3f0b27092f0a0f2f082f0b2f0a0b1f0f081f091f170b17370b1f0a08273f08090b0e0d,
    0x010f27081709170a170f081f090e0f1f08270b270a2f1f092f1f09081f1f]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos0774 : Checked
    (route true [11, 9, 8, 12, 10, 7, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01271f1717080a08]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos0857 : Checked
    (route true [10, 0, 4, 9, 7, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01172709270a1f2709272709091f171f09092f08270e0e171f090d1f1f090a270c09]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos1104 : Checked
    (route true [2, 5, 1, 0, 11, 9, 1, 5, 0, 4, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1,
      0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1107 : Checked
    (route true [8, 0, 11, 9, 1, 5, 0, 4, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5,
      4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos1204 : Checked
    (route true [11, 9, 1, 5, 0, 4, 9, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5, 4, 3,
      9, 1]) := by
  apply checked (s := stream [
    0x010f0f0f0909]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos1267 : Checked
    (route true [10, 9, 13, 4, 12, 7, 2, 1, 10, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012737082f0d2f091f092727082727080e272708271f080a270e0c2f0d370908]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos1453 : Checked
    (route true [9, 12, 0, 3, 11, 13, 2, 12, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080b2f270f08170e091f1f1f09170f080f0e08090b0c3f170e17081f170f081f0e090b171f090c0e,
    0x011f2f0827371f0e08170f080f0e1f0f08170e0d08092f271f0e]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos1476 : Checked
    (route true [11, 1, 3, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09370b0d1f0f08370e1f08171f0e0f0b3f1f0b0e2f080a2f17080f081f0b170f081f09270b0e0d08,
    0x013f0f171f08080e270917273f1717080e0c0827]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2078 : Checked
    (route true [6, 11, 5, 7, 9, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f271f08273709270c0d08171f080917170f082709082f090b]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos2309 : Checked
    (route true [11, 13, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0a082f0b0f0f081f09170f0f08170a08270b0f1f08090a0d0c081f0b170f1f080f0a0a090e0d170b,
    0x01270f170817170f0f080f0a0f090a0e170b0c080f0f170808092f2f1727081f0f2f170a]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2396 : Checked
    (route true [5, 0, 3, 8, 4, 3, 7, 12, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f092f1f0827091f270827080b2f370a0d17090a2727093717090a0c1f1f091f0f090a1717090c0e,
    0x01272708]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos2397 : Checked
    (route true [12, 0, 3, 8, 4, 3, 7, 12, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1727080f0f08081f170a0f0f080f0e080b0f090a1f1f0917093f1f080f090a0c170f08170a17090e,
    0x013f2f0f080f0e081f09]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos3139 : Checked
    (route true [1, 2, 4, 0, 5, 3, 1, 11, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f1f080e2f0a1f270a0d2f17090f17080a2f370a2717090a0c1f17092f0a1f080827270a0d0b]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3475 : Checked
    (route true [0, 5, 9, 12, 3, 4, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7,
      4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f3f09]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos3582 : Checked
    (route true [0, 11, 2, 5, 7, 10, 8, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f370a0d171f27370a0d0d0b171f2f3f0a0d0d09]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3782 : Checked
    (route true [7, 5, 9, 12, 10, 11, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080d170a093f080b0f173f3f0c2f080d170a093f080f173f3f0c2f080d170a093f080b0c0d170a09,
    0x010f170f173f3f0c2f080d170a093f080f173f3f0c2f]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos3837 : Checked
    (route true [9, 4, 5, 7, 10, 8, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117271f0f082f1708090a0d]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos3878 : Checked
    (route true [4, 10, 5, 9, 12, 9, 7, 1, 4, 3, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4,
      10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f170f3f092f080f172f0d090c2f080f172f0d092f080f172f0d170a090c2f080b0d170a370809]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos3899 : Checked
    (route true [4, 9, 7, 1, 11, 10, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170f17172f0d172f0d27080b172f0d172f0d27080b0c2f080d170a093f080d170a0f2f0927080d0b,
    0x01170f17172f0d172f0d0c27080d170a0937080d170a3f0d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3936 : Checked
    (route true [13, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4036 : Checked
    (route true [3, 4, 9, 1, 7, 3, 11, 1, 9, 7, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d092f080b2f080f3f092f080f172f0d092f080b2f080c0d170a093f080d170a3f2f08270d2f080d,
    0x01170f170f3f092f080f172f]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos4442 : Checked
    (route true [0, 3, 8, 11, 0, 2, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f271f0a092f0c3f1f0a1f0c0a1f170a0d270e]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4747 : Checked
    (route true [5, 3, 8, 9, 11, 0, 5, 10, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f08270a272f091717090a0c0e37270a2f2f0a2f2f080a0c271f083f0a172f092f1f080a0c0e08,
    0x0127170a2f270a1f27080a0c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4840 : Checked
    (route true [5, 9, 13, 11, 5, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos5166 : Checked
    (route true [4, 3, 9, 1, 7, 4, 10, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17370d170a2f08090f17370d170a2f08090c37080b0d170a093f080d170a0f37092f082f0d2f080d,
    0x01170f170f172f0d170a2f08090f172f0d170a2f08090c37080f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5221 : Checked
    (route true [10, 9, 1, 7, 11, 10, 9, 1, 7, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3708170a3f27080d170f170f27090f37090f3f090b0c2f080d170a0937080d170a3f270d27080d0c,
    0x010f2f170a09]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5290 : Checked
    (route true [2, 1, 7, 10, 11, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x01172f0d1f08]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos5352 : Checked
    (route true [3, 1, 2, 4, 5, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0827092717080a0e0d0c3f1f0a2f370a2709271f080a271f081f091f1f080a0e0c271708270a0d08,
    0x013f2f0a2f171f080a1f170a0a171f08170b2f1f0a0a0e1f1f0827092717080a1f17]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos5403 : Checked
    (route true [0, 9, 5, 4, 10, 1, 7, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127270a17272f0a0d0b2f3f0b09]) (n := 100)
  decide +kernel

/-- 52 leaves below the indicated path. -/
theorem tilePos5636 : Checked
    (route true [10, 1, 2, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08093727170a0b1f090a0c0f0f080f0a1f0a2f2709270f081f0f0a17090b0e17170e0a0c1708080d,
    0x0a170f0817091f0f080a0c0f08080f0f080f0a0f0927170a0a170f0a0f0f0f080b0f0f080a080f17,
    0x010f1f080f0f080a0f0f08170a0f090f17080f090a0c170f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5746 : Checked
    (route true [7, 2, 11, 12, 7, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f090f1f080a0c0d0f0f090f0f090a09171f0a270b0f0f0f090a0f0f0a1f0b0c0d170f0f090a090b,
    0x010f0f080f0a0f1708170a0c0f0f09170a0f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos5749 : Checked
    (route true [4, 2, 5, 8, 0, 10, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127170f08170f08090b1f1f090a171f1f09370a0b082f27092f1f091717090a171709370a080b09]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos6468 : Checked
    (route true [7, 9, 11, 1, 5, 3, 7, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01171709170b271f0a091727092f0b1f1f091f0b090d370b]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos6785 : Checked
    (route true [10, 1, 7, 11, 6, 12, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x010f0f090f17090c2727090f0f08270a0c0d2727090a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
