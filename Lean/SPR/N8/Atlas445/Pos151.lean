import SPR.N8.Atlas445.Pos145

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
theorem tilePos0184 : Checked
    (route true [12, 1, 0, 11, 9, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0277 : Checked
    (route true [7, 1, 1, 0, 1, 5, 9, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos0356 : Checked
    (route true [10, 11, 13, 9, 7, 5, 1, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f1f09270a1f2f082f0c270e2f1f0c0a081f370809]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos0835 : Checked
    (route true [10, 9, 7, 1, 5, 7, 11, 9, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0f081f1f080f080a27270f0817172f0d172f0d172f0d0c0b172f0d1f0c0a0f080d090d0f08090d0c,
    0x01171f3f1f08172f172f0d172f0d0a0917080d090d1f080d171f093f1f081f0c]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos0847 : Checked
    (route true [1, 3, 11, 9, 0, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012717082f0b270d1f1708270b1f0a3f2f090e2f1f080d0c2f2f0b1f09370d082f1f080a]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1713 : Checked
    (route true [13, 0, 12, 8, 10, 11, 7, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f091f0b3f3f270a082709172f080b0a372f272709090e1f1f2f08083f092f1f2f081f09080b0a0c,
    0x01172708]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1865 : Checked
    (route true [9, 11, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x08091f0b373f372f080d0e271f1f08082f271727080d0a1f17082f1f1f08090a080c09170f080b0d,
    0x01171708271f17371f27090a0d0c]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos1950 : Checked
    (route true [6, 4, 12, 0, 8, 2, 10, 11, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171709272f09081f0e1f2708171f0809270e0a372f1f092f0b270e080b]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos2297 : Checked
    (route true [8, 2, 10, 4, 12, 0, 8, 6, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080f0f08090a1f170f0f081f09080a0b2f2f091f1f090b0e2f0f0f0809171f090b2f3f090e0c0d08,
    0x0b373f090c0d0f0f080f17090a1717090b0f17080f17080b0e171708171f08090c1f0f0f09080f17,
    0x01171709170b171f090c0f0f082f091f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2508 : Checked
    (route true [8, 9, 13, 11, 0, 12, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f1f1708081f2f0f08080b2f0c270e09272708170e1f0c0d]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos2614 : Checked
    (route true [10, 1, 7, 2, 13, 4, 12, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e0c270f0f0e0827090f0f0817080e270f0f08170e082f091f0f0f080817090a1f1f080f090e0c0d,
    0x011f0f0f0e0827090f1f080f0f080f0a082f09270f08]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos2789 : Checked
    (route true [9, 8, 11, 0, 5, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127272f27271f0808270c0a090e1f2f171f08273f080b0a092f0c0e271f080d]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos3036 : Checked
    (route true [12, 10, 1, 9, 4, 0, 12, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f0a0a0f37080f091f0f2f082f0a080a0c0f0f081f0f080a1f2f0b271f0f081f0a0b0a0c170808,
    0x010f0f08]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos3162 : Checked
    (route true [12, 2, 10, 8, 11, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a2f0a37081727092f17082f17081f0a090e0c1727270809171f090a27170a08272f1f0a090c0e,
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3200 : Checked
    (route true [12, 5, 10, 2, 1, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3526 : Checked
    (route true [2, 1, 7, 5, 9, 12, 3, 4, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1,
      6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3675 : Checked
    (route true [8, 7, 5, 9, 12, 3, 11, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos4159 : Checked
    (route true [4, 12, 7, 1, 10, 9, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a081f1f17090a272709080d0b170f081f17080a1f17081f17080a0b090a1727091f172f09090a0e,
    0x011f1f170837090a27370a371f17080a1f0e0c172f0a0d1f270a08372f2f0a0a27271f08]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4201 : Checked
    (route true [11, 6, 5, 3, 8, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b09270e1f2f370a0908271f0a370b1708270f082f0c270f080a1717082f0a0b271f0a08092f0e0a,
    0x0127270a2f0b2f082727370d2f0f08270a0c0d172f1f17080a0d]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos4252 : Checked
    (route true [12, 1, 3, 0, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01371f272f2f0e0f0b080a2f090c]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4400 : Checked
    (route true [8, 7, 2, 4, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f27091f0b1f1f091f27083f09080f17090c0a2737091f0b270c1f2709171709270b08270c0a0d0b,
    0x011f270817170909271f2f09090d371f2708090a]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4584 : Checked
    (route true [2, 11, 7, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a1717082f0b370a0827170b270a2f2f270b0c270a080d2727170b081f0a0b172708170a1f0b090e,
    0x012f0f0a0f09170b270f091f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos4867 : Checked
    (route true [13, 11, 5, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117271f2f1f082737090b0e270d0a0a2f0d]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos5074 : Checked
    (route true [2, 1, 7, 4, 10, 1, 9, 1, 7, 3, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717092f0d3f2f0b0b27080d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5179 : Checked
    (route true [8, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5217 : Checked
    (route true [8, 7, 4, 10, 9, 1, 7, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 68 leaves below the indicated path. -/
theorem tilePos5302 : Checked
    (route true [9, 1, 9, 1, 0, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0908170f0a0b0f0a090c080f0f170927082f0b0f0a090f1f270f0a082f082f0b0f0a090c3f080b,
    0x0c081f170a0f0a0f0f0f090f0a090c2f0f0a080b0f0a090c0f0f0f09090f0f0f090f0f0f09090c0f,
    0x0f090f0f090f0a0c0f0f09080b0f0a090f0f0f0f09090f0f0f090f0a090c0f0f0f09090f0f0f0909,
    0x010f0f0f090f0f090f0a0c0f0f09080f]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos5490 : Checked
    (route true [5, 4, 9, 10, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f17083727090e270d0a17271f080a080c170d0f170a0f1717080a271f081f09080c270d090b0a0e,
    0x17370a0a272708171f272f090c0a1f0d0f0f0a0f0f0f080a2717082f09080c270d0917170f080a1f,
    0x0117]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos5571 : Checked
    (route true [4, 5, 7, 10, 1, 9, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e0f17080a0f0f080f0e170f090a3f17091727080a0c0d0b270f0909081f171f08080f1708090e0a,
    0x0a080f1f0809170f1f081f0e0827090b1727080f1f08090e0f0f0a1f0917091727081f0a0f0f080f,
    0x013727171f08]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos5665 : Checked
    (route true [7, 1, 2, 11, 6, 12, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f170817090a0c0f0f080f090f17080f090a3f170f1f080b0837092f171f08080f0f08090a0c0d0b,
    0x011f1f082f090f17081f0a0f17080f091717080a0c0d0f17080f17080a0f1f080f09]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos5764 : Checked
    (route true [0, 11, 2, 5, 8, 7, 10, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0f0f09170f080a0e0c0d0f0f090f0f090c2f0f0a0f1f081f0a0c0d0a0f0f0a17091f170a0a090b,
    0x080a2f2f081f0a090f0f08270a1f17091f17090e0c0f0f090f0f080a1f0f08170a0e0f0f090f0f09,
    0x01172708270a1727]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5853 : Checked
    (route true [2, 5, 10, 0, 6, 7, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080f0a0f090f0f080f090a170f09170a0f0f08170a1f09270f090a0c080b0c170f0f091f0a0c09,
    0x010f0f080f0a1f1f081f091f17080a0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5996 : Checked
    (route true [3, 11, 12, 7, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos6247 : Checked
    (route true [11, 6, 5, 3, 9, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01171f2f090b1f0a1f1f2f0b0b270a09]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos6600 : Checked
    (route true [9, 1, 0, 11, 2, 12, 1, 10, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f0f081f2709090c0e1f1f2f0909171f09271f0a09081717170a090c2f1f170a092f270a0c0e0d0b,
    0x012f1f0a0f1709270a1727091f170a0908171f091f170a090c171f091f0f080a]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos6661 : Checked
    (route true [0, 10, 1, 9, 4, 6, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x270a090a170e2f270b271f17082f0f0f080a0b090a2f2f0b1f270f082f3f0a0b1f0e090a0d3f0e0c,
    0x01371f1f]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos6868 : Checked
    (route true [8, 5, 3, 7, 2, 11, 13, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0127170f0b080f0f080f1f080f1f080b090a171f08170b2f0f1f08170f0a0b090a0c]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
