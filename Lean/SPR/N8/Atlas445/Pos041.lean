import SPR.N8.Atlas445.Pos035

/-!
# Kernel checks of 816 closed cells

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

/-- 39 leaves below the indicated path. -/
theorem tilePos0370 : Checked
    (route true [2, 12, 8, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x091f2f0b0a2f170e271f0e0d1f0a082717081f1f081f081f0a091f0c0c271f0f082f0d091f0c0e0b,
    0x012f1f0f090b1f0a37082f0f080c370e27170827170f080c0b2f2717080b0d1f0f170f080b0e]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos0771 : Checked
    (route true [2, 8, 12, 10, 7, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f080f0b0f080a27080f0f0f0f090a0c0f0b1f171f080c0f0b0f080a171f0b080d170b17370b080c,
    0x010f0f0a0f0b0f080f0f0f0f090a0c0f0b0f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos0792 : Checked
    (route true [2, 7, 6, 11, 13, 12, 9, 3, 8, 4, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f170b]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos0798 : Checked
    (route true [12, 9, 10, 8, 4, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1f080d091f0a172f37090b2f1f0809270a0c2f081f270f083f091f0e0b270a27081f1f1f09090c0e,
    0x01273f2f092f0a0b1727]) (n := 100)
  decide +kernel

/-- 83 leaves below the indicated path. -/
theorem tilePos1092 : Checked
    (route true [9, 5, 0, 4, 2, 1, 5, 0, 4, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0,
      5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1116 : Checked
    (route true [8, 0, 2, 5, 0, 1, 11, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4,
      3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos1243 : Checked
    (route true [10, 2, 11, 13, 12, 7, 1, 3, 4, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f27090b1f27082f090a171f090c0e1727081f0a1f1f090c1f2709170c0e0d081f2f1727080c0809,
    0x01272f1f090e3f17092f0a1f0b1f1f091717090b27171709080a0c172709]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos1262 : Checked
    (route true [11, 12, 0, 2, 1, 10, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012717082f0a270d3f0927372f0a0b2f091f0e0e1f08]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos1349 : Checked
    (route true [8, 13, 11, 12, 8, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f27082f1f270c271f0c0e090d]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos1471 : Checked
    (route true [13, 12, 0, 4, 1, 3, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0a0f080e2f0f081709270f0e1f0f080b1f082f0f0e0f080a0e0d0c1727080917081f0f0817090b0a,
    0x0e170f08270f080f080e0d0c17170e0f081f0b090f0f0e170b1708270f090f09170f08170b0f270b,
    0x011f0f0f08090f0f08270f0e]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos1583 : Checked
    (route true [5, 1, 7, 10, 13, 2, 4, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01371f091f271709080b27270b0a1f2708370a0e1f1f083f2f090b27370b0a1f27090e0c]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos1843 : Checked
    (route true [5, 0, 10, 1, 9, 5, 6, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f0b37080a0e170f082f17080a270b1f1f3727080a09273f092f1f2708090b3f271f080b080a0e0c,
    0x012f270a2f1708271708]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1889 : Checked
    (route true [11, 5, 10, 7, 1, 6, 10, 5, 7, 11, 5, 9, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1717172f090d0f0b2708170a090c1f0d2f080f270827080a0f0b093f08092717270809272708080a,
    0x011f1f17171727090d0f0b170a092f08]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos2488 : Checked
    (route true [10, 13, 8, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f3f270a09173f090a172f090d2f0c]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos2493 : Checked
    (route true [8, 7, 2, 11, 0, 13, 5, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f2f3f0a1f0e091f0c2f0d0b1f0e]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2543 : Checked
    (route true [11, 0, 10, 5, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127170a1f17082f0a0b17270827170a0b092f170908370f0a0f090f080a172f090f0a0e]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos2870 : Checked
    (route true [1, 12, 13, 3, 8, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09091f0c0e0a080d172f171f08170b080d272f0f17081f27082f0b0d090e080b3727171f08090a0c,
    0x011f0f0f0817090a1f1f3f171f080a090e08271f090f1708370f1708090e0a1f2727080927171f2f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos3080 : Checked
    (route true [10, 0, 2, 4, 6, 12, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f081f0a170f08170a0e1727090f0f080a2f17082f0a0c2717082f0a0e0d]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3121 : Checked
    (route true [8, 4, 6, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117171f0a0a]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos3154 : Checked
    (route true [9, 10, 1, 11, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c081717270817091f1f090f1708090c1717080f1f08091f08270d1f0f08270f270a0b090c080a0d,
    0x0f1708271717080a0a170f17080a090c170f081f1f0a0a2f1708081f2717080a1f17082f17080a09,
    0x011717171f08080a0f170a09]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos3245 : Checked
    (route true [10, 1, 7, 6, 4, 7, 5, 10, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012717081f08171717172f0d0d1f081f080d0d090f0f171f17080d0d090a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3390 : Checked
    (route true [2, 7, 1, 4, 10, 5, 9, 12, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9,
      1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3783 : Checked
    (route true [12, 9, 12, 10, 11, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos3842 : Checked
    (route true [3, 5, 9, 1, 0, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0908090c270f0a081727081f080b0f0a090c170a09170f2f0927082f0b0f2f0f0a090c0f0a0908,
    0x0f0f272f0f0a08090f272f0f0a08090c270f0a0817270817080b0f0a090f0f272f0f0a08090f270f,
    0x0127]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos4117 : Checked
    (route true [6, 11, 12, 0, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f270a09]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4661 : Checked
    (route true [10, 8, 9, 11, 0, 12, 3, 8, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090e171f080f0f080a3f1f0a0e08171f081717080a2f270a0e272708171f080a370c1f1f0a0e080d,
    0x0127170a271f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4853 : Checked
    (route true [4, 0, 5, 3, 9, 8, 6, 11, 12, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f17082708370e0b2f3f27080b0a2f2708271f081f1f08082717080e0b1f17082f2f083f0e0b0a09,
    0x011f1708]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5216 : Checked
    (route true [11, 10, 9, 1, 7, 4, 10, 9, 1, 7, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d2708172f0d27080c2f080f3f092f080f3f092f080c2f080b0d170a0937080d170a3f270d27080d,
    0x01170f17172f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5246 : Checked
    (route true [0, 3, 4, 1, 9, 7, 3, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x010f272f08270a092f0a]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos5583 : Checked
    (route true [1, 11, 9, 0, 5, 3, 1, 2, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080a0f09170f09080b1f2f081f0a1f080f171708082f170f08080c1717080a1709170f0e080b0d,
    0x012f17080f080f0f0f08080f]) (n := 100)
  decide +kernel

/-- 52 leaves below the indicated path. -/
theorem tilePos5783 : Checked
    (route true [3, 13, 2, 4, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171f09171709090e0c170f0a1f1f090f0f080f0a0b0f0f080f0b090e171717090f0f09090e0c0a0d,
    0x0f0f080b0f0f0a09171f090c0e0a0f1708170b0f0f081f0a1f2f090b0f0f081f0a0f27080b090e0f,
    0x010f0f090f0f08170b270f0f080a090f27090c0e0f0f082f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6448 : Checked
    (route true [0, 9, 11, 6, 5, 10, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x170a270e170f0a0f27090f0f080a0c2f1f0a0e0b1f1f0a170e271f0a1f271f0a090c1f1f0a0e0b0d,
    0x011f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6581 : Checked
    (route true [5, 3, 8, 0, 2, 11, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x27090b09080a172f091f081f2f2f0a092f080a1f0e0e2f1727081f370b0a09172f270f080a090e0c,
    0x0127172f091f0b091f1f1f0b091f2f081727091f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6845 : Checked
    (route true [11, 5, 3, 1, 7, 2, 11, 6, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f0f08171f080b1f270b09170f081f0f0a0b37170f090b09080a1f1708270b170f081f1f080b0a0e,
    0x011f1f091f2f0809170f0a2717090908171f090b]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos6899 : Checked
    (route true [8, 11, 6, 9, 5, 10, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x011f272f17080a0a]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos6957 : Checked
    (route true [13, 4, 9, 5, 10, 0, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x080f0f080f17080f0f08090e0a0c0b0f1f0a0f0f08170a0a270f081f1708171f1f0a0e0a0c0b0809,
    0x011f1f370a0a171f09170f17081f0a0c0a0f0f0a0f17]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
