import SPR.N8.Atlas445.Pos113

/-!
# Kernel checks of 740 closed cells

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
theorem tilePos0082 : Checked
    (route true [9, 11, 5, 1, 0, 2, 4, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3,
      1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos0363 : Checked
    (route true [6, 5, 8, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f1f27270817081f0d3f0a09170c0b]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos0372 : Checked
    (route true [4, 13, 9, 12, 8, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x17080b170c1f0e1f271f090b1f0e271f08170e0d272f08170e0a270c1f0f081f0d270a170e08090b,
    0x011f1f0f082f0d09272f]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos0451 : Checked
    (route true [2, 8, 0, 12, 4, 3, 0, 2, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x013f2f0b2f271709083f270c0d172f082709272f2709080c2f3f171f090c080d0b0e]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos0452 : Checked
    (route true [9, 8, 0, 12, 4, 3, 0, 2, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x082f2f081f172f092f09080b0e0c172f082f271f091f0b1f0e080e2f1f092f0b17171708090e0c0d,
    0x011f170b170b3717270b27092f0e082f370e0b0e2f2f1709370b]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos0661 : Checked
    (route true [11, 7, 10, 7, 2, 10, 1, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0d0f0f082709270a0f17080d0c17080f0b0f0f080f0b0f08090f17080f0b0f080f0f080f08090a0d,
    0x0f1f080f171f08080d0c0f0b1f080f0f080f0b0f08090f1f080f080f0f080f08090a172f080f1708,
    0x010f27080f170f08080d]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos0668 : Checked
    (route true [7, 8, 5, 4, 0, 3, 2, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f2709]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos0822 : Checked
    (route true [8, 6, 5, 7, 4, 9, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0a090d172f091f171f090a09170f091f0a08270c370d0a0b1f17091f09170a2f1f091f091f0a0b08,
    0x011f2f08272f0809171f090d1f271f0809170d0a1f0c1f1f0a171f0a092f2f1f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos0903 : Checked
    (route true [1, 3, 9, 11, 2, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x2727082f090f080b0a0c272f09273f090a1f2f0817270a091f2f090a271f09170a080c0d270f0a08,
    0x010f0f090f1f2f090b0a2717081f1f0f08090b27]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1149 : Checked
    (route true [11, 5, 1, 0, 2, 5, 0, 1, 11, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1,
      0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f09090f0f0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a,
    0x010f0f0f0f0f09090f0f0f09090a0f0f]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos1490 : Checked
    (route true [7, 10, 9, 13, 4, 5, 0, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x08171f090e2f170927170e270a0b27081f0f080e0c0d171708171708270e0c1f091717081f0e0d09,
    0x17081f170917080e2f170e2f0f082f0d1f090b1f081f2f17080b17080a172f090e0c1f0f081f0a17,
    0x011f17091f0a2f09]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos2283 : Checked
    (route true [3, 13, 11, 5, 0, 8, 2, 10, 4, 5, 0, 8, 6, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f17090f1709370f17080e270b371f0909080a]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos2326 : Checked
    (route true [12, 4, 8, 12, 0, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0817170f080a090f0b17170f08170b0c0f0f0f08080f0f0f1708080c3f080a171f080b090e]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2445 : Checked
    (route true [5, 3, 1, 2, 11, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137270a1f08]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos2496 : Checked
    (route true [11, 7, 13, 5, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e272f082f09370e09171f081727081f27090a0b2727080d370c270e2727092f2f092f090b09080a,
    0x01273708271f2708082f0e2f27090b092f1f2f090b1f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos2716 : Checked
    (route true [7, 3, 12, 8, 9, 11, 7, 5, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011727081709171f080a271709171f080a0c171f0827092f17090a272f090c0e]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos3147 : Checked
    (route true [9, 4, 0, 12, 3, 1, 11, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a0d0b2f172f080a1f3f0a08370f1f080a1f370a082717270817090a1f2f17090f080a080d0b09,
    0x01170f081f0f080a1f172f090a0d170f0f080a1f170f080a0e1f1f1f2708]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3234 : Checked
    (route true [12, 10, 9, 8, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f1f0f090a0c]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3484 : Checked
    (route true [0, 5, 9, 12, 10, 4, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7,
      4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f3f09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3595 : Checked
    (route true [12, 1, 7, 4, 6, 7, 3, 2, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3765 : Checked
    (route true [2, 12, 3, 4, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4166 : Checked
    (route true [13, 5, 3, 1, 0, 2, 4, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a1f270d0b1f0c1f2f0a1f0b2727083f0b0d0908370c1f1f1f0b091f1f170809271f090b081f0c0a,
    0x011727091f3f0d1f2f080b092717]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4275 : Checked
    (route true [7, 2, 4, 5, 1, 10, 7, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0b1f2f27080917172f08090a172f173f091f1f08081f372f082f0c090a0f1f091f0a0c0d0d0b09,
    0x0117170a1f2f081f2f08]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos4562 : Checked
    (route true [10, 8, 2, 4, 0, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f082f091f0a1727092f0a0e2727091f0a271f0a0e082f2f09270a272709270e080d]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4622 : Checked
    (route true [7, 12, 8, 3, 6, 9, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27080d27272f090d091f17090b2f1f1f09270b3f0d0a272f1f09271f080d0a09271f1f090d0b080c,
    0x012727082709170b2f27270827093f0b0a082f1f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos4648 : Checked
    (route true [3, 1, 11, 9, 0, 5, 3, 8, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f080c0e081f27082f0b1f1f082f0b2f0c0e3f171f0809270c2f1f090a2f272708091f0c0e080d,
    0x013727093f2f090e171f082709171f080c171f081f090a1f1f091f1f090a]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4704 : Checked
    (route true [5, 10, 8, 2, 4, 0, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0b1f17090c270a171f092f0a1727090c0e1f1f082f091f0a2f27081f0a0c271f082f0a3f0c0e08,
    0x0127]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos5034 : Checked
    (route true [5, 10, 11, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f2f0d2f082f0d2f0809]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5191 : Checked
    (route true [0, 11, 10, 9, 1, 7, 3, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272f0809]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5348 : Checked
    (route true [12, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos5572 : Checked
    (route true [11, 5, 7, 10, 1, 9, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f0f080f0b081f090f17081f090e0f1f0817170a0f0f0a0a0827090f0f081f0a37090e0a]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5936 : Checked
    (route true [9, 13, 4, 5, 0, 10, 1, 2, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x0c272f090d2f0e092f1f0a2f0c270e082f2f0e2f0b372f0e1f1f08270e0c2f27082f27080c0d080b,
    0x01372f0a2727091f1f08]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos6042 : Checked
    (route true [0, 1, 9, 4, 12, 10, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x011f37092f1f08273f0b270a0917170b2f1f1f080b092f17080a271f370b090c0d0b]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6462 : Checked
    (route true [12, 0, 9, 4, 1, 5, 3, 7, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f27080c0f0f09270a271f0a0c1f1f09171f080a2f271708090c0e09272f170b0e2f372f090e090b,
    0x011f1f0a272f0a0e]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6630 : Checked
    (route true [13, 10, 12, 0, 2, 4, 13, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01171717093f0a0e271f1f0927270a0b1f1f090d3f080e1f1f17092f17090b2f080e0a0c]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6829 : Checked
    (route true [2, 1, 7, 11, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x012f1f1708271f0f17081f0a0c0b1f0f1f1f0a0c0b37171f0f08170a0c0b080d2f0a0c0b]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
