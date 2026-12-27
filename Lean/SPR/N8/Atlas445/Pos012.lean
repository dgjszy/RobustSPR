import SPR.N8.Atlas445.Pos006

/-!
# Kernel checks of 747 closed cells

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
theorem tilePos0213 : Checked
    (route true [8, 0, 2, 4, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos0384 : Checked
    (route true [1, 7, 6, 12, 10, 13, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x27170b0b272f17090817092f1f170b1f0c1f0a080f090b171f081f1f2f0b080b27090d0c17170b0a,
    0x01273f1f0b081f0a]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos0488 : Checked
    (route true [6, 11, 9, 0, 12, 8, 10, 4, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f1f081f1f0809370e1f2f082f270b1f2f080d1f0e08372f2f0b08370e090b]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos0540 : Checked
    (route true [1, 5, 11, 3, 2, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f0f080f0f08270e0f0a2708171f080f080b0c]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos0570 : Checked
    (route true [2, 5, 7, 1, 10, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f0f08270f0f080b0b1f09172f27080b0c2717080e]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos0625 : Checked
    (route true [9, 1, 3, 5, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f0817090b0e0d0f0f0e0f0b27270a0e1f08271f1f0e170a0c0f091f0b1f270b2f0e0f080e0d080c,
    0x0b08272f0f17080a170f08270b0e082f0927170f0f080f0b080c17091f0b1f271f270b0c081f090f,
    0x01171708170b2f1f0b1f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos0644 : Checked
    (route true [7, 13, 3, 9, 12, 4, 8, 10, 5, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x091f0b2727270b0c3f0b090d1f1f0b271717080b171708171f080b0d0c0f170b270f17080b0c090a,
    0x01171709170b171708170b170f091f0b090c2f2f1f0b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0741 : Checked
    (route true [7, 1, 2, 5, 1, 4, 0, 1, 0, 5, 1, 3, 1, 5, 0, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos0873 : Checked
    (route true [5, 3, 9, 1, 7, 11, 9, 7, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1f1f0837091f27090a273f27091f27090a0d0b083f2f1727080b091f1f2f09092f1f2f09090b080c,
    0x01172708172f090b1f2f081f17081f0c0b27171f080b0a09]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos0911 : Checked
    (route true [2, 1, 7, 4, 9, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x080f17090a0f0f091717090a081717080f17090a0c0f0f09171f090a1717091f1f090a082f0c0d0b,
    0x012f270a1f270a373f0a081f0c0d1f2f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos1298 : Checked
    (route true [9, 6, 12, 10, 8, 4, 13, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f0c0e2f27082f0e0d2f2f17080a1f1f0a0e2f0d081f1f082737092f270b1f0d080e0b093f170e0c,
    0x01271f0b1f0e272f082f1f090a1f27270809]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1475 : Checked
    (route true [12, 13, 7, 4, 1, 3, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0c171f0b170b171717080e270b0f1f080f0b272727080817172f08080b0e0d0c0a0827092f17090b,
    0x011f2717091f17271f1f090e0d2f0908]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos1572 : Checked
    (route true [11, 12, 7, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x081f090a0e0c0d0f27080b080f2f08091f172f08372f090c170e080f1f08090f2f081f0e17090b0e,
    0x011f170f2f080e1f0f27080e2717172708080a172f08171f2f08]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos1723 : Checked
    (route true [12, 9, 10, 1, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e0d080f0f0809270f0f080f0e1709081f090b0c0f0f0e170f080b0f0f090f0e0f0f090b0c170908,
    0x0e1f090f0f080f0f080e0d0827090f170f0e0817090b1f17090f0f080f0e1709270f080f090f0f08,
    0x01170f0f080f0f08]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos1777 : Checked
    (route true [5, 0, 10, 1, 11, 9, 6, 5, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0117372f08092f0c272f3708091f1f080c0a272727081f2708270e0a09270c0e]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos2047 : Checked
    (route true [4, 12, 0, 2, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01172f0927091f0f090a0f082f0e]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2229 : Checked
    (route true [13, 5, 10, 8, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f172f272f08170b0809170f080f1f0809170b271f0a0f17081f0b270a090c0a0e]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2411 : Checked
    (route true [12, 8, 4, 10, 7, 12, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x270a1f1708081f17080a17270817091717080f090a2717091f170908170f0809270f081f0e0a080b,
    0x0137]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos2476 : Checked
    (route true [1, 0, 9, 13, 11, 7, 12, 3, 1, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01371f091f170a1f09271f0a27091f1f090c0d0b]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2487 : Checked
    (route true [7, 11, 9, 12, 3, 13, 8, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f3f0a1f0e37270a1f0e1f2709270c2727090a1f27090e272f081f27080a370e0d0b09]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2490 : Checked
    (route true [4, 0, 13, 5, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f0f1f090a]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos2797 : Checked
    (route true [4, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c0b1f27092f170f08090b270c371f091717082f0a0f090f0f0908171708170927080d0b270c0a09,
    0x012f17081f27090a1f0c1f2f3f0809172f1708090e17171708092f0e0d2f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos2833 : Checked
    (route true [12, 3, 8, 2, 11, 7, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x092f090817271f09080f170809172f270e1f09080b0a370f2f0809271f0927271f09080b0a0c0e08,
    0x012f17091f0f270a170b1f09080f2708270917271709080f1708090a0c1f1f2f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos2834 : Checked
    (route true [5, 10, 8, 2, 11, 7, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e080f1708090a1f2f08171f08090c172708271f09091f1f09171f080f1708090b0a1f2f090c0e08,
    0x0127270a27091727082f091f27080c0e171f081f27082f0e080f1f0809171f0817270827]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos3392 : Checked
    (route true [10, 5, 9, 7, 1, 4, 10, 5, 9, 12, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5,
      5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f173f3f0b2f083f3f0b2f080c0d170a090f3709080f173f3f0b3f3f0b0c2f080d170a3708090c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3509 : Checked
    (route true [8, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3551 : Checked
    (route true [2, 12, 10, 11, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3861 : Checked
    (route true [8, 9, 4, 10, 0, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos3865 : Checked
    (route true [0, 10, 9, 1, 9, 1, 5, 11, 10, 0, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0a0d090f0f170f0a0d090c2f0f0a080f0f1f0f0a0d090f0f1f0f0a0d090c270f0a080b0f0a090c,
    0x090f0f170f0a0d090c2f0f0a080f0f170f0a0d090f0f170f0a0d090c270f0a080b0f0a090f0f0f17,
    0x010f0f0f170f0a0d]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos4092 : Checked
    (route true [5, 7, 10, 1, 9, 4, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f171f0a1f2f17080a090f1f090c1f0e0a]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos4244 : Checked
    (route true [4, 5, 3, 8, 7, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f2f081727092f0b270c08091f2f270b090a]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos5095 : Checked
    (route true [10, 4, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08170a0937080f173f27080d170a0937080b0c0d170a093f1f0a080d170a173f2f082f0d2f08090d,
    0x01170f170f173f0d2f08170a0937080f173f27080d170a0937080b0f173f0d2f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos6056 : Checked
    (route true [8, 10, 0, 9, 11, 5, 10, 7, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x1f0b3f1f0b0a0e0c272f091f0a1f170b27170b0a0e2f1f0a2f0b171708270b1f17081f0b0a0e0c0d,
    0x01171f091f0a27270a271f0a0a0e27170b1f170b0a170f08]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos6556 : Checked
    (route true [6, 11, 12, 3, 1, 0, 2, 11, 5, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012727270a170b09271708081f0e173709270b1727090817271f0b0927080d2f0e0a]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos6615 : Checked
    (route true [5, 7, 10, 1, 2, 4, 6, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f27092f2f090a1f1f270a1f08092727271f0a0b090a0c1f0e]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos6848 : Checked
    (route true [12, 10, 1, 7, 2, 11, 6, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f090b0a170f08170a0e170f080f0f08092f0f0f0809080f0f080f0f08090a1f0f080f0f080a0e0c,
    0x01170f080f0f08090f0f081f09080f0f080f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
