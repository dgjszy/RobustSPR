import SPR.N8.Atlas445.Pos095

/-!
# Kernel checks of 762 closed cells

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
theorem tilePos0030 : Checked
    (route true [9, 4, 5, 1, 0, 9, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0204 : Checked
    (route true [12, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2,
      1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos0322 : Checked
    (route true [5, 0, 9, 1, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0b0d1f080e0b27270d170b091f17091f0a17092f1f090b0c3f17092f0f0827090b2f0c270e17080e,
    0x270f080e17081f1f0f080e17080d17270e0a1f0f09170b170f090e1f170e0a2f080c271f170b2f17,
    0x011f]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos0700 : Checked
    (route true [3, 11, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f373f1f172f081f0b2f09080a0c170b2f0908]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos0900 : Checked
    (route true [7, 9, 6, 4, 2, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x272727080d271717090b271f090a272f0f08170a0b083727090c2f272f09091f1f0908170c0d0b09,
    0x012f371f1f0a091f27092f0a081f2f090c0b1f1f27090b0d]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1293 : Checked
    (route true [4, 12, 7, 9, 10, 1, 4, 13, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f1f27080b0a1f1f091727080b1f0c09]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos1378 : Checked
    (route true [10, 9, 13, 11, 0, 12, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x08080b1f1f0f090b0f080a370e171f09170e0c0d1f0f081f17081f0a370c0d17091f0e09270f0a08,
    0x170f09170e0b0f081f0f0f090b0a170f090e172f09270a0f0e0c171f090f081727091f0f0e090f0f,
    0x01170f09]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos1828 : Checked
    (route true [3, 0, 12, 4, 9, 1, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f270f0f08090c1709]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos2339 : Checked
    (route true [3, 7, 11, 5, 9, 5, 1, 5, 10, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos2361 : Checked
    (route true [0, 10, 2, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01372f0f0a170e170d0d2708]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2423 : Checked
    (route true [11, 7, 12, 3, 1, 2, 11, 6, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f0a27092f27081f09081f1f0837082f0d27090a37171708091f1f090a1f0e0e]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos2526 : Checked
    (route true [3, 8, 7, 9, 13, 4, 0, 3, 5, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0a09271f0908271f091f080a2717080e0c271f0a27082f170a0e1f1f091f082f17080a1f0e0c0d,
    0x01272f092f091f082727090a37170a1f080e1f2f092f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos2604 : Checked
    (route true [1, 7, 2, 13, 4, 5, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090d1f2f0827092f27080e17270827091f1f081f090a1f270827090e0c273708272f082f090c0d0b,
    0x011f1f1708082f09171f081f090e17270827092737080a271f090e0c1f27082f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos2712 : Checked
    (route true [3, 5, 8, 9, 11, 7, 5, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27080c0e2737082709271f0b0a271709171f080a0c1f1f09171f082f090b2f27090a1f2f090c0e08,
    0x011f1f081f093f0a2727091f2f080a1f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos3071 : Checked
    (route true [0, 2, 11, 6, 5, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f0a3f370a0e17170a0d1f2f0a171f0a1f17082f17080a0c0e17270a0d0b]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos3130 : Checked
    (route true [11, 7, 12, 3, 1, 11, 6, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f0a0f27080917171f080837090b171f090e1f170a1f17091717080a081f0f0a092727090e0a]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos3251 : Checked
    (route true [2, 8, 5, 7, 6, 11, 7, 5, 10, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x082f1f09270827080b1f27092f0837080a1f171f17080b090f1f090a2727081f0a27270a09080c0b,
    0x01272708271f08091f270917]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3445 : Checked
    (route true [2, 1, 7, 6, 4, 10, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717370d0d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3678 : Checked
    (route true [2, 12, 10, 11, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos3857 : Checked
    (route true [3, 9, 1, 1, 9, 4, 10, 0, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x0c1f0f0a080b0f0a090f0f0f2f09093f0c270f0a080f0f2f09090f2f090c1f0f0a080b0f0a090c08,
    0x0f0a370b0f0a2f0d090c0f0f0f1f0f0a0d090f0f1f0f0a0d090c270f0a080f2f0f0a090f2f0f0a09,
    0x010f270f0a370b0f0a2f0d090f2f]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos4073 : Checked
    (route true [0, 3, 12, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0f090a0e2f170917170a17090a1f2f08170f090a0e08272f1f092f0e082f090b1f272f080a090c,
    0x01170f0f0a0f090a1f0f090f0f0a0f090a082717090b2709170f09170f0a17090a27]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4552 : Checked
    (route true [9, 4, 7, 12, 10, 1, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a080d0f17082f0a1f1f08370a081f1f0a2727081f1f080a0c2f370a080d0b372f0a37270a0b090e,
    0x0127270a372f0a0b3f1f0a371f0a0837370a1f1f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4594 : Checked
    (route true [1, 9, 11, 0, 12, 10, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f0a17170a081f1f0a0d1f1708370a1f1f0a0817170a27080d0b]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4600 : Checked
    (route true [7, 9, 4, 7, 12, 10, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d172f080c0b171f09171f090a2f17091f17090a0f17093f0a0c1f1f091f1f090a271f0a0c0d0b09,
    0x01172f090f1f090f17090a1f1f0a]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos4638 : Checked
    (route true [2, 11, 5, 0, 3, 1, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f081f0a2f272f08080b171f0809]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos4711 : Checked
    (route true [7, 5, 3, 8, 9, 4, 0, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01172f08370a271f09370a2f0b0c271f091727080a2f0b1f2f092737090a0c0e]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos4821 : Checked
    (route true [9, 4, 5, 10, 13, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2708371f170808270d171727080a0937171708090b0e]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4822 : Checked
    (route true [11, 5, 10, 13, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171f1f08171708090a0e271f1f080a1f270a272f0a081f2f0a1f3f0a080b1f1f0a273f0a08090e0a,
    0x0117]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4887 : Checked
    (route true [12, 2, 8, 10, 6, 11, 12, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x091f27091f170a09080c2f2708271f080a1f0f0f080a0f17080a0927270a271f081f17080a090c08,
    0x01170f090f0f090a1f1709170f090a082f171f09]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5015 : Checked
    (route true [0, 10, 11, 1, 9, 1, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f0809]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos5613 : Checked
    (route true [9, 10, 8, 11, 0, 5, 3, 1, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f08170f092f1717080f0f080e0d080f1f080f1708170f080e080b091f1f1f092f170808090c0e0d,
    0x01170f170809170f1f081f170808090e1f2f170f0f080f0b08271f1708080c090e17]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5616 : Checked
    (route true [3, 8, 2, 11, 7, 5, 3, 1, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e27270f270a0c2709080f17080f170817270e0a3709081717170908270f2f081709080a0c0e0d08,
    0x010f2f080f1f0a1f0b0f0f080f0b1f091f0f17081f09080c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5908 : Checked
    (route true [3, 11, 13, 5, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6307 : Checked
    (route true [0, 9, 11, 6, 12, 3, 0, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f0a270f08270f080a0c2f2f0a0e27270a270b271f17080a1f272f0a090c0e0b272727090a2f080d,
    0x011f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos6341 : Checked
    (route true [8, 10, 7, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f171f080a]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos6598 : Checked
    (route true [4, 2, 12, 1, 10, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0117170a1f170a1727090f17090a0b091f270a2f170a1f1f2708091f2f090a0b0908]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos6917 : Checked
    (route true [12, 3, 8, 0, 2, 11, 5, 1, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x01170f1f080a170b27170f080a2f0b0e370f0f090a3f0b1717081f081f170b270f08080a0e0c]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
