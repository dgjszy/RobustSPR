import SPR.N8.Atlas445.Pos030

/-!
# Kernel checks of 776 closed cells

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
theorem tilePos0122 : Checked
    (route true [8, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 83 leaves below the indicated path. -/
theorem tilePos0170 : Checked
    (route true [9, 5, 0, 4, 2, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos0211 : Checked
    (route true [11, 5, 1, 0, 2, 4, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f09090f0f0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a,
    0x010f0f0f0f0f09090f0f0f09090a0f0f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos0456 : Checked
    (route true [4, 12, 10, 0, 2, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0a1f270b270917170827092f0c0e371f2f080e2f1f0e0c0d2f1f090a080b272f0827272f0b080b09,
    0x012727082f0c171f08270e2f1f0e0d081717080a2f270b27]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos0543 : Checked
    (route true [10, 2, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x091f0e0b2f0a0f080e1f1f0f080b1f2f1f0c17082f0e0b270a1f1727081f0c0b1f0a091f080e0d0c,
    0x01271f1f0e0b3f1f2727090c1f090b0d1f082f0a17170b27270f081f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos0592 : Checked
    (route true [2, 7, 11, 13, 3, 12, 9, 8, 10, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x013f2f270827080b171f081f1717080e0b092f17083737170f080e090b2717091f2727080e0b090d]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos0686 : Checked
    (route true [7, 1, 10, 4, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01271f0a2709370b2f2f0b3f0b0a]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos0833 : Checked
    (route true [10, 7, 2, 7, 1, 5, 7, 11, 9, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x2f0d0a0f080d090d090d271f0917091f270a1f0f2717370d170c0b0d0917370d270c0a0f08090d0c,
    0x010f17092f1708270f080a17270f0817172f0d17]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0864 : Checked
    (route true [13, 12, 8, 9, 3, 0, 11, 9, 7, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x27093f0b2717092f0b0a171f09270b1f27092f0b091f2f081f1f0809271f090b1f17092f0b0a080c,
    0x012f2709]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos0950 : Checked
    (route true [10, 8, 9, 6, 11, 5, 3, 9, 13, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1f0909270f090a0c27270b1f09170a1f370b1f1708091f1f080a0c082f2f0b2f09270a2f3f0b080d,
    0x012f2f0b2f091f0a272f092f]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos0953 : Checked
    (route true [1, 9, 3, 6, 4, 12, 3, 9, 13, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f1f2708081709]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos1058 : Checked
    (route true [10, 8, 0, 4, 5, 9, 8, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01172708171f0809171f082f0a0a]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos1355 : Checked
    (route true [5, 8, 7, 3, 9, 11, 13, 0, 5, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f082f1f0c271f080927080b2717091f270e2f080b1f080a2f1f271f08090b1f080c172f09170c0e,
    0x011f1f091f0e]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos1596 : Checked
    (route true [6, 2, 11, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2727081f170808093f2f3f0c270e2f2f2f0c0908090b270e]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1890 : Checked
    (route true [12, 10, 7, 1, 6, 10, 5, 7, 11, 5, 9, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos2143 : Checked
    (route true [6, 2, 4, 5, 8, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f1f082f0b1717090f1f082f090a0d0c371f0b2f08271f0f0809270f08170a0f081f0e0d0c080b09,
    0x081f0a093f171708271f080c0a0b0f1f08270a1727082f0a0c1f1717090b170a270e080f1f081f0b,
    0x012f1717]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos2421 : Checked
    (route true [0, 12, 3, 1, 2, 11, 6, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01371f09370a271f083709270d2f1f080a370e0c2f08]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos2475 : Checked
    (route true [2, 13, 11, 7, 12, 3, 1, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090b271709091f1f081f0a170f080f0a170e271f090c1f1f08170a1f0c1f0e0d0b27271f080b0908,
    0x011f27081f27082f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos3123 : Checked
    (route true [4, 13, 0, 5, 3, 1, 11, 6, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0a2717091717080a1727082f0a0c27270a0d0b1f0f08170a1727091f0a1f27090d0b270e08090a,
    0x011f1f272f27080a1f0e1f0d0a091f1f0a3f]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3163 : Checked
    (route true [9, 10, 8, 11, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f17171708092717082f0e0e0a]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos3386 : Checked
    (route true [11, 5, 9, 1, 7, 11, 3, 5, 9, 12, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5,
      5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f0b2f083f3f0b2f080c0d170a090f3709080f173f3f0b2f083f3f0b2f080c0d170a090f3709080b,
    0x010f173f]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos3512 : Checked
    (route true [5, 3, 4, 9, 1, 7, 10, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f2708170a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3635 : Checked
    (route true [8, 7, 3, 11, 1, 9, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3716 : Checked
    (route true [12, 9, 12, 3, 11, 9, 1, 7, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4482 : Checked
    (route true [10, 8, 11, 0, 2, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01270f08270a272f090c171f091f0f080a271f0f08090c0d1f0e2f270a08272f092f081f0e0a]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos5213 : Checked
    (route true [4, 3, 9, 1, 7, 4, 10, 9, 1, 7, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080f0f0f09170a2f08090f0f0f09170a2f08090c27080b0d170a093f080d170a3f2f082f0d2f080d,
    0x01170f170f3f170a092f080f3f170a092f080c2f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos5530 : Checked
    (route true [9, 13, 11, 5, 7, 3, 1, 9, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f08270f170809171f090f1f080e1f2f090c0d080f1f08170b09]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos5594 : Checked
    (route true [4, 2, 6, 5, 3, 8, 2, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f0a2717080f17081f0a173f09080b09]) (n := 100)
  decide +kernel

/-- 55 leaves below the indicated path. -/
theorem tilePos5839 : Checked
    (route true [9, 6, 5, 4, 3, 8, 0, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080f0917080a0d0c080f0f27080f090c0f0f080f0f081f081f170817080f270a0f080e0d0c080b09,
    0x1708270b0c0b170f090f0f080f090f0f0a0f090a0c0f170a0f0f080f0f080a170f090f0f08080f0f,
    0x010f170a0f0f080f17090a170f08170f0a17080a1f170f080a0e0d0c1717]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos5859 : Checked
    (route true [9, 10, 8, 7, 6, 7, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f0a091f0f0f0a0a0f0f09090b0f170a170f0a0a0f0f0a090f0f0817170a0a0f0f0a090b080d0c,
    0x010f0f090f0f0a0f0f0a090f0f0a0f090b0f0f09170f090a0f0f0a0f090b08170f090f0f0a0a]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos6106 : Checked
    (route true [9, 7, 10, 4, 13, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x011727171f09090f0b09]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6137 : Checked
    (route true [8, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x3f371717080c083f171708170b080c1f2f081f1f270a1f0b0908172f09272f270b0a080c0d09270b,
    0x011f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos6380 : Checked
    (route true [13, 11, 12, 7, 3, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f0b090827170a27270a0b2717092f1f090b0927170a1f1f08270b0b271f09171f08270a0b09080a,
    0x011f1f08270b1f1f081f0b09370b2f270a1f0e272f090b0f0f08170a1717080e]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos6418 : Checked
    (route true [12, 0, 9, 4, 6, 5, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f3f0b0a27270a0c27270a0e1f27170a09270b271f17082f1f080a090c37371f1f080a3f0c090e0b,
    0x012f2717080b]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos6492 : Checked
    (route true [4, 6, 12, 3, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a0c2f272f080a0e272f271f080a091f1f17080a0e080d1f1f3f0e2f1727081f17080e09080d0b09,
    0x01272f1708270e0a27171f081717080e0a271f081f17080e080f0f081f1f090a1f171f08]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos6872 : Checked
    (route true [3, 0, 1, 9, 11, 13, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x011f1f081717083f08371f2f081f1f08272f080e0d1f0b090c0e]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
