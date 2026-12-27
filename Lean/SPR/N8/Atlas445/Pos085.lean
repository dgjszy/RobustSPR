import SPR.N8.Atlas445.Pos079

/-!
# Kernel checks of 791 closed cells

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

/-- 70 leaves below the indicated path. -/
theorem tilePos0251 : Checked
    (route true [11, 5, 0, 1, 9, 4, 5, 0, 1, 5, 0, 1, 1, 0, 5, 1, 2, 11, 3, 1, 0, 5, 4, 3, 2,
      1]) := by
  apply checked (s := stream [
    0x0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0c0d09080a,
    0x0f0f0f0f090f0f0f09090f0f0f09090a0c0d080a0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f,
    0x0a0c0d080f0f0f0f090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0c0d09080f0f0f0f1709,
    0x010f0f0f0f0f090f0f0f0f090f0f090f0f0f0909]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos0566 : Checked
    (route true [6, 12, 9, 8, 3, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f08170e083f27092f0b1717170b0b1f0f08170f08270c0b0d080a0927270f081f170917080a090c,
    0x011f27081727082f]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos0603 : Checked
    (route true [7, 2, 1, 3, 6, 12, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x170e08170f080e1709170f0f081f0c2f270a0a1709081f090b1f3708170e171f170a081f090b0c0d,
    0x01170f1f08080f0f080e0f09170f0f08270a1f0e0817090b272f08172708270e17090b0c170f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0657 : Checked
    (route true [0, 2, 10, 1, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos0826 : Checked
    (route true [8, 7, 6, 12, 7, 4, 9, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0a090f0f09270a08271f082f090c17370a171717090a09171f0a271709090817271708090c0d0b0a,
    0x170809171f08171f08090f0f092f170809081f1f090c0d0b1f170927270827091f0c0d0f1f0a0f1f,
    0x01171f082709171f0817]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos0838 : Checked
    (route true [0, 9, 8, 5, 7, 11, 9, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012f17091f0a270927170a17090b]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos1072 : Checked
    (route true [9, 8, 10, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x081f0a090b2f37170a1f27080a1f0f09270a090b081f2727092f0a1f27081f2708093f0a080b0c0d,
    0x011f0f0f092f0a0b270f1f0817091f27080a0b081f0f17083709370a0b0c1f0f0f09270a1727]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1174 : Checked
    (route true [8, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1192 : Checked
    (route true [12, 0, 4, 2, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos1201 : Checked
    (route true [9, 5, 0, 4, 9, 1, 5, 0, 4, 9, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0,
      5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08090c,
    0x010f0f0f09090f0f0f0f0f090f0f0f09090a0f0f0f0f0f090f0f0f09090f0f0f0909]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos1451 : Checked
    (route true [9, 5, 0, 3, 11, 13, 2, 12, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x17170b270e27170c1f0e0d08090b2f17081708272f1708170e090b0c1f1f1708091f08170f080c0e,
    0x012f2f082f17092f0e091f0f082f0d170e082f2f0c2737370e08]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos1609 : Checked
    (route true [2, 4, 5, 0, 3, 13, 2, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271f09370a2f0f08082f17081f170f0808090b1717090f082717091f0e2f0f08080b0e]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos1913 : Checked
    (route true [9, 13, 11, 12, 0, 8, 2, 10, 11, 5, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f270e1f27081f0b1f0e0c08272f08272f081f0e080d1f27082f1f2f082f0d0c08091737082f090b,
    0x013f]) (n := 100)
  decide +kernel

/-- 49 leaves below the indicated path. -/
theorem tilePos2270 : Checked
    (route true [0, 9, 10, 1, 4, 13, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080f090c1f0f08080f0f0f08080f091f080a0f2f080f080f0b0f0f08170b0f090f0f08080c0b090d,
    0x080c0f080b090f17080f17080f1708080e1f0f0f08170b0f17080f17080f0f080b0d0c090b170f17,
    0x011f2f0f17080b09270f0917080f0f080f3f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos2418 : Checked
    (route true [2, 4, 6, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27080908271f081f2708090a171f090c1f3f091727090a2f081f0c081f2f0927080d0b2717080e09,
    0x0127270a2f170817082f0a2f27082f1f09092f2f]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos2441 : Checked
    (route true [10, 8, 2, 4, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127171f09091f27090a1717090d271f0a0e1f0c]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos2657 : Checked
    (route true [7, 2, 13, 4, 7, 5, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f270a172708171f080a1f2f090c272f0a0d2f0e0b1f27081f27080a09]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos3255 : Checked
    (route true [12, 7, 6, 11, 7, 5, 10, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f081f0a170f0a17090b170f09170f090f090b0a0f17090f17090a09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3291 : Checked
    (route true [2, 12, 9, 7, 1, 4, 3, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3393 : Checked
    (route true [12, 9, 7, 1, 4, 10, 5, 9, 12, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5,
      9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos3584 : Checked
    (route true [9, 5, 7, 10, 8, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f092708171f27091f080a09171f17270827080a090c]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos3649 : Checked
    (route true [2, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117172f0d1717092f0d0b172f0d1717092f0d0b0c27080d]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos3879 : Checked
    (route true [11, 10, 5, 9, 12, 9, 7, 1, 4, 3, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4,
      10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170f3f092f080f172f0d092f080b2f080f3f092f080f172f0d092f080b2f080c0d170a090f2f0908,
    0x010f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3964 : Checked
    (route true [12, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f09]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4523 : Checked
    (route true [5, 3, 8, 6, 2, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127172f082f1f2f090b08270c092727370b090a272f270a2f082f0e092f2f1f08090a081717080c]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos5041 : Checked
    (route true [3, 11, 9, 1, 7, 10, 4, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a2f080937080f173f0d2f08170a0937080b0c0d170a09370f0a080d170a173f170a270d2f08090d,
    0x01170f170f17370d170a2f080937080f173f0d2f08170a0937080b0f17370d17]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5336 : Checked
    (route true [8, 7, 4, 3, 9, 1, 7, 3, 11, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos5532 : Checked
    (route true [0, 10, 1, 9, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a091f2f17080b271f081708171f082f09171709080b091f1f1708091f17170817090b0917080a0d,
    0x011f1f0f08170f08]) (n := 100)
  decide +kernel

/-- 49 leaves below the indicated path. -/
theorem tilePos5667 : Checked
    (route true [1, 9, 11, 6, 12, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c171f0f0f08090c2708170f0f0f080809370f0f080b0f0f080f0f080b0f1f0817080a090c0d080b,
    0x0f080f090f17080f090a0c0d1717091727090a080f0f080f090f17080f0927170f0b080f0f08090d,
    0x010f0f080f0f080f090a0f0f080f1f080a0f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos5968 : Checked
    (route true [2, 11, 5, 0, 6, 9, 1, 10, 4, 13, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x2f170b272f080e2f1f1f082f0e09370c08272f083f083f27080e0d0927172f0827272708080d090b,
    0x01371f0e]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6013 : Checked
    (route true [7, 10, 1, 2, 12, 4, 0, 6, 1, 9, 11, 5, 3, 8]) := by
  apply checked (s := stream [
    0x011f2f08171f08270a371f0a0e271f093f0a171f08370a0e0d0c2f0b]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos6065 : Checked
    (route true [11, 5, 10, 8, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x270f08171f0a0a0e0c272f0a0f170a2f0b0e0f170a2f0b2717082f17080a0e0c0d370b3f270b0a08,
    0x0117171f0a092f0b271f0b0a1f0b17270a371f0f080a0e371f17080a]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos6161 : Checked
    (route true [10, 9, 7, 11, 13, 9, 5, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x08271f080b170a371f271f080b091f370b0a0e172708171f09270a090c27272717080b09270c0d09,
    0x0127270a272f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6273 : Checked
    (route true [11, 5, 3, 9, 1, 7, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012717171708090b370a37171f08172f09271f08090b0c2f1f090a08]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos6295 : Checked
    (route true [2, 1, 4, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0b091f1f1727090b090a270c2727271f081f080b272f1f0a170e2f0d0b0a091f0c0817270a0d0e0b,
    0x012727081f1f0a0e272f37370a0b1f3f0b0a091f1f080d1f0c171f172708]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos6680 : Checked
    (route true [0, 2, 4, 6, 5, 10, 0, 1, 9, 4, 13, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f2f0a1727091f0f08170f0a0b0c0e2f272f090a0d]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos6683 : Checked
    (route true [11, 6, 5, 10, 0, 1, 9, 4, 13, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01271f2f0a27080a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
