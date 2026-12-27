import SPR.N8.Atlas445.Pos143

/-!
# Kernel checks of 782 closed cells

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
theorem tilePos0146 : Checked
    (route true [12, 1, 0, 11, 9, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0236 : Checked
    (route true [12, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos0583 : Checked
    (route true [2, 7, 11, 13, 3, 5, 9, 8, 10, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x082f0c0e0b091f37091f0f080e27272f0809271f0b27080e0b270f0e27092f1f1f0827090e0b090d,
    0x01270f08270e3f27081f271708090e0b0f17081f0e3f170f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1219 : Checked
    (route true [8, 9, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos1315 : Checked
    (route true [4, 12, 0, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f090a1f0e0f0f09081f0c0937270b1f270b0d170c270e270f0e0f080f0f090b1f0c090a1727090e,
    0x01171f091f17]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos1317 : Checked
    (route true [1, 2, 13, 11, 12, 0, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f080f081f27081f080d17091717081708170e1f090c0f2f0e0f080b]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1653 : Checked
    (route true [2, 11, 7, 5, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f3f1f2f08270a2709080e1f09271f2f1f2f2f0b0c080e0f09080b]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos1655 : Checked
    (route true [5, 6, 8, 3, 9, 11, 7, 5, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f08172f0f09082f0a270b1727082709171f081f090b2f1f2f081f09080a0c08]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos1666 : Checked
    (route true [12, 6, 3, 9, 8, 11, 0, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0d0f0f0e0817170f080e0f1717080f080e090b170f081f0f080e0f0f08080f0f1f0e0e17080b0a0c,
    0x080e2f0f090a170f0f080f080c0f0a09170f080b0f1709170e170f0e09270f0c0f0f080e1f1f0e09,
    0x01172f0f0b17]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1692 : Checked
    (route true [9, 10, 1, 11, 0, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090b3f271f081f0e08171708092f2717080827090b0c271709170908272f081f27082f090c27080d,
    0x011f0f0f081f0e080f0f0809173f081f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2093 : Checked
    (route true [5, 1, 7, 3, 13, 11, 2, 5, 8, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080f092f0b0f170817090f170817090b0e0f170817090f170817090b171f0817170f09080b0e0c0a,
    0x0117270f2f080e081f0b0f17081f09171f1f09080e0c0f17]) (n := 100)
  decide +kernel

/-- 54 leaves below the indicated path. -/
theorem tilePos2129 : Checked
    (route true [13, 4, 12, 7, 2, 1, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x17081f0e2f090827090f17080f2708270a271f0b170f080e0f0f08270b1f17080e0d0c0827090b0a,
    0x0c080f0f08091f170f0b171f270f0b0e080f0f080f0b17170f08170b080e0d0c1709080b0f17080f,
    0x010f17080f0f0a0f090f0f080f0e17091f17170a08270f0f08080e0d]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2210 : Checked
    (route true [13, 0, 8, 10, 11, 5, 7, 9, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f170817091f0f0f080f090c2f0b17270a0f0b0f2f081f0f0a170b0f1f0809080c0d0a]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos2266 : Checked
    (route true [3, 1, 4, 13, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f170f0b081f170f1f080f1f081f090d0817091f0f0b17090f08080e0c2f0b]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos2377 : Checked
    (route true [2, 1, 4, 0, 10, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01273708]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos3073 : Checked
    (route true [10, 7, 2, 11, 6, 5, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117170a3f1f0f080a0c2f2f0a0e1717082f0a1f170a272708171f080a0c0e091f2f0a1f2f0a090d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3494 : Checked
    (route true [2, 1, 7, 5, 9, 12, 3, 11, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1,
      6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3657 : Checked
    (route true [8, 7, 5, 9, 12, 3, 4, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos3748 : Checked
    (route true [4, 9, 1, 7, 3, 11, 1, 9, 1, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08172f0d370b2f080c0d170a0937080d170a3f2f080d170f17370d170a2f08092f080d170a370d0b,
    0x01170f17172f0d370b2f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos3818 : Checked
    (route true [10, 4, 9, 1, 7, 10, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d170a2f08092f080f17370d170a2f080937080b0c0d170a09370f0a080d170a0f3f092f0d2f080d,
    0x01170f170f172f0d170a2f08092f080f17370d170a2f080937080b0f172f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3925 : Checked
    (route true [3, 11, 9, 7, 1, 3, 1, 9, 6, 11, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0d092f082f080f172f0d170a2f08092f080b0c0d170a09370f0a080d170a0f3709270d2f080d,
    0x01170f170f172f0d092f082f080f172f0d170a2f08092f080b0f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos4034 : Checked
    (route true [0, 3, 11, 1, 9, 7, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f272f08270a092f0a]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4114 : Checked
    (route true [2, 13, 4, 12, 0, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x091f1f08080b270e1f27092f082727081f0a270e272708270a080b271708271f082f0a0b2f0e0d09,
    0x011f17081f2f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos4679 : Checked
    (route true [7, 1, 3, 6, 9, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f09270927271f0b0a37092f0b0d]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos5132 : Checked
    (route true [11, 3, 1, 9, 7, 1, 3, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x2708170a3f0d0c170f172f0d092f080f172f0d092f080c0d0f08170a2f0d0b173f0d0a092f2f0808,
    0x011f170f17172f0d370b0d0f08170a090d0f08170a3f0d170f17172f0d370b0d0f08170a090d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5146 : Checked
    (route true [8, 9, 7, 1, 3, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5205 : Checked
    (route true [8, 7, 4, 3, 9, 1, 7, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos5208 : Checked
    (route true [3, 9, 1, 7, 11, 3, 9, 1, 7, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6,
      7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a090c0f27170a090f0f0f09170a090c0b0d0f08170a090d0f08170a0f37092f082f0d2f080d0c,
    0x01170f0f0f37090c170a090d0f08170a3f2f082f0d2f080d170f170f1f170a090f3f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5473 : Checked
    (route true [3, 8, 6, 2, 12, 4, 3, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x083f1f0f090a270b17170a37270a0837270a0b1727081f0b0937170a270f0a0b1f2f08090a080d0c,
    0x0137172f081727080a08270f0f0a0a170f0f0a081f0b371f0b1f090a]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos5574 : Checked
    (route true [6, 4, 5, 3, 8, 9, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127273708271f1f08080b09]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5604 : Checked
    (route true [4, 0, 5, 3, 1, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090e0d0b271f0817080f170817090f0f09080b1f0f17080f1f08170f08080d0b1709170f09080a09,
    0x01271f2f0909171f1708091f17171708170f080a090e1f2727081f08]) (n := 100)
  decide +kernel

/-- 51 leaves below the indicated path. -/
theorem tilePos5696 : Checked
    (route true [12, 7, 1, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f080f090f0f0817090a1f27080f0f090a0917370a170f0909171709170f0817090a0b080e0c0a,
    0x0f090a0f0f080f0f0b0a17270a090f0f090f0f0917090a080e0f0f080f0f090a0f0f080f0f090a0b,
    0x013717090f170f080a0f0f0f080a170b37090e0c0f0f]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos5763 : Checked
    (route true [4, 2, 5, 8, 7, 10, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1717090b1717090a2717090f0f090a09273f2f090b1f1f090a2f1f17090b1717090a0908]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos6122 : Checked
    (route true [2, 1, 4, 10, 13, 12, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0a0f27080b0c0f0f0f08091717080b2f0f08170f080b0a171f0a170f0f080b1727090a090c080d0e,
    0x17080a171f090b0f0f090f0f080b0f0f0b27080a2f17082f0b3f080c080f0f09171f080a2f0b0f17,
    0x011f0f1708090f0f090f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6305 : Checked
    (route true [3, 7, 2, 11, 6, 12, 3, 0, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x170b170a2f270a2f0a0e1f1f08272f081f0a272709270a0c0e092f270b270a1f2727081f0a0e090d,
    0x0127]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos6744 : Checked
    (route true [7, 9, 4, 12, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f09171f090f0f09270b080a0c171717090a0f2709171f2708091727081f1f0b09080a0c0d093f0b,
    0x011f0f27090a2f1f0917]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6780 : Checked
    (route true [12, 3, 9, 7, 11, 13, 5, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f0f0a091f27170a090c0f0f082f0b0f17080a0f0f090f0f090a0f1708172f080b17170b0a080c09,
    0x0117]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
