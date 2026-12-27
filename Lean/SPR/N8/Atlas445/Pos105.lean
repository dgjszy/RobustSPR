import SPR.N8.Atlas445.Pos099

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
theorem tilePos0044 : Checked
    (route true [9, 5, 1, 0, 11, 2, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0059 : Checked
    (route true [7, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos0533 : Checked
    (route true [12, 9, 8, 6, 5, 4, 3, 2, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x171f0817080f3f1f080b0a0e090b17170927271f080b1f270a170e17170a17082f0e270c0a090b0c,
    0x170a170f080f080f0a170e091f2f0e2727270b090a27170f0817170a0c081727080f172f090b080a,
    0x011f0f08270c]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos0734 : Checked
    (route true [13, 5, 4, 9, 10, 13, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f0f0b0f0b]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0783 : Checked
    (route true [12, 1, 11, 6, 12, 9, 3, 8, 4, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0f0e170a170f08170e1f2f08170f0e080f0f080a17093f0e0c1717080a0b2f170f0e0f0e170a0b08,
    0x011f0f08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1124 : Checked
    (route true [12, 0, 1, 11, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9,
      1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos1544 : Checked
    (route true [6, 4, 5, 8, 10, 13, 4, 12, 0, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f271f082f081f0e091f170f08090f082f0e0a]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos1691 : Checked
    (route true [12, 2, 10, 1, 11, 0, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f09081f1f08271708081f270827090d0b2f091f171708082f271708080b1f090a0c3f1f0a170908,
    0x01272717080827271708080b27091f2708172f080b17090a372f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos1766 : Checked
    (route true [8, 11, 12, 6, 3, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f27370c0d170b0e]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos1856 : Checked
    (route true [2, 6, 4, 0, 5, 10, 1, 9, 12, 6, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0a090f1f08170a090d0b271708170f082f0e0c2717083f0a0d1f1f082717081f1708270a0c0d0b08,
    0x01171708273f0c0e2f1708270e27270a090d272f2717]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1969 : Checked
    (route true [2, 11, 0, 12, 8, 2, 6, 10, 5, 4, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012727082f370e08273708091f3f082f090b]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2324 : Checked
    (route true [1, 12, 0, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f08081f0a08370f0b0f090f0f0f080808271708172708170f0a080d27090a0c0f0f0f08270a080b,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos2884 : Checked
    (route true [0, 12, 3, 8, 9, 4, 7, 5, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f2708082709271f2708080a271f2708082f092f271f0a083f090b3f37270a08171f08090a0c0e,
    0x01172708170a27272f080837091f170b0a0c]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3095 : Checked
    (route true [1, 11, 13, 2, 5, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a1f17080d1f170a2f09270d2f2f0a271f0809370d0c271f09081f0d371f0a2f08170d1f080a0b,
    0x0137270a271f09171708090c1f0d1f1709082f170917]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos3096 : Checked
    (route true [2, 8, 11, 13, 2, 5, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f0a0f1f090e1f081f0d1f1f0a1f1709370a0c1f0d2f1f0a0f1f09270a0c270d0e2f080b1f0d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3333 : Checked
    (route true [8, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos3637 : Checked
    (route true [2, 1, 7, 10, 11, 1, 9, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717092f0d3f270d0b1717092f0d3f270d0b0c27080d]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos3687 : Checked
    (route true [0, 10, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272f082f0d2f0a270a09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3695 : Checked
    (route true [8, 7, 10, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3781 : Checked
    (route true [0, 5, 9, 12, 10, 11, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f2f0a]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4211 : Checked
    (route true [9, 4, 13, 12, 3, 8, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0c0d1f272f090d0b1f270a270b2f1f09270b2f2709270b0e171f091f2f080a0c0d2f27090b0908,
    0x012f2f0a1f1f091717090a092f0b1f2709270b172f090c373f0a]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4335 : Checked
    (route true [3, 8, 9, 13, 4, 12, 0, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171f080a370e0c08271f091f0b2727091f0e0c1f2f09371f0b0a1f1f080e3f1f1f080a1f0e0c080d,
    0x01171f08270e2f170b171f080e27]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos4512 : Checked
    (route true [8, 10, 0, 11, 7, 9, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e0f1709172f080a2f270a0e0c17170a171f0a090f17092f0f080a0e27170f0a0927270a0e0c0d0a,
    0x0117171f090a1f2f081f0a0f0f090f0f090a082f0f083f0a]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos4556 : Checked
    (route true [2, 4, 7, 5, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f0a1f2f080b271709170a1f0b092f27081f0a2727081f0a0b2f170a1f0b0908]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos4671 : Checked
    (route true [13, 11, 9, 5, 3, 13, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f093f0a1f0c271f091f0a0b]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4975 : Checked
    (route true [10, 5, 9, 7, 1, 7, 5, 5, 11, 3, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01372717172f0d0f0f0b0a0d092708092f083717082717172f0d172f0d0a0d092f082708090c]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos5131 : Checked
    (route true [7, 4, 3, 1, 9, 7, 1, 3, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x0937080d170a3727080d0c170f172f0d092f080f172f0d092f080c0d2f08170a2f0d0b173f0d0a09,
    0x011f170f17172f0d370b0d0f08170a0927080d170a3f0d170f17172f0d370b0d1708170a]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos5220 : Checked
    (route true [3, 9, 1, 7, 11, 10, 9, 1, 7, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170f2f090f3f092f080c37170a0f1f170a090c0b0d2f08170a092f080d170a3f2f082f0d2f080d0c,
    0x01170f3f170a090d2f08170a3f2f08270d2f080d170f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos5255 : Checked
    (route true [4, 9, 1, 7, 10, 4, 1, 9, 7, 3, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6,
      7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0d0d170a2f08092f080d170a370d170f17172f0d172f0d0c27080d170a0937080d170a3f0d0b,
    0x01170f17]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5259 : Checked
    (route true [2, 1, 7, 3, 11, 1, 9, 7, 3, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717270d0d]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos5414 : Checked
    (route true [11, 10, 8, 7, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f0a0b271f082f2f0a0b090d2f1f09372f0a0b081f171708171f1708090b2f2f1f080b080d0a0d,
    0x011f170a170a271f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5766 : Checked
    (route true [4, 9, 5, 8, 7, 10, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a090b171709171f090a171717080a1f17090a09171f092f2f090a2727090f17082f090a090b08,
    0x01171f080f17090a171f0a1717090a09171f081717090a171f091717]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5797 : Checked
    (route true [7, 5, 10, 8, 6, 2, 11, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a1f0f0a170f09091717090f0f090a0f0f0a09080f0f090f1708090f0f08170a0f0f0a09080a0c,
    0x010f0f080f0f080a0f0f08090f0f0a17]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6174 : Checked
    (route true [2, 7, 12, 3, 1, 11, 6, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f0b1f1f080a1f17081717080a0e1f1f083f0b1f1f081717090b08373f0b0a1f27091f1f090a0e0c,
    0x012f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6302 : Checked
    (route true [3, 7, 9, 4, 6, 12, 3, 0, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x27080a270b271f082f270b0a0c091f2f273f0a09090e3f1f1f082727080a2f27080c2f1f080e090d,
    0x011f2f0a1f27081f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6843 : Checked
    (route true [10, 0, 2, 11, 6, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0a0c2f0f0817270f080b09370e0f170f0809170e0a1f2f1f080927082f0e171f0f08091f0e0a0c0d,
    0x010f0f0f0809170e0f1f090a17170f0a090f1f09]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
