import SPR.N8.Atlas445.Pos021

/-!
# Kernel checks of 755 closed cells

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

/-- 83 leaves below the indicated path. -/
theorem tilePos0039 : Checked
    (route true [2, 5, 0, 4, 2, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 58 leaves below the indicated path. -/
theorem tilePos0105 : Checked
    (route true [2, 11, 5, 1, 0, 2, 4, 5, 0, 1, 9, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3,
      1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x010f0f0f0f0f0f0f090f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0138 : Checked
    (route true [8, 0, 11, 2, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5,
      4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0232 : Checked
    (route true [12, 1, 11, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos0427 : Checked
    (route true [2, 11, 5, 8, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01270f08270e271f09271f1708090e0b]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos0429 : Checked
    (route true [13, 9, 11, 5, 8, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0b2f0a092f170827370b0c270a08272708270a370b3f270b27170b2f272f0b0e080c27270b0a090b,
    0x011f1f0b2f1f17080b0c2f271f080b0d272f090a3f3f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos0548 : Checked
    (route true [12, 0, 9, 1, 3, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x170e1f0f0a170e0c27080f0f0e0a0f092f0f0b0b1708172f0b0f09170f090b1f080c270f0f090b0e,
    0x010f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos0720 : Checked
    (route true [3, 11, 0, 12, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01172f272f170b2709170b0a0c082f09]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos1571 : Checked
    (route true [9, 10, 13, 4, 12, 7, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0137170f2f080e2709172f082709173f080f1f08091f27090e0c0d0837170909]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos1984 : Checked
    (route true [2, 10, 11, 12, 0, 8, 2, 6, 10, 12, 4, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090c0e081f17091f0b1f2f081f0b1f1f09171f080b1f27080c0e080d172708272f1f0927090e0809,
    0x01172f08170b0f1f08170b0f1f08270b1f2f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos2097 : Checked
    (route true [1, 7, 10, 13, 11, 2, 5, 8, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080f0f080f090b271f0f090b0e2f1f17090b1727080e0c1f0f0f090b2717090e271f09370e0c0a0d,
    0x010f0f0817090f0f080f090e372717090b0c0f170827091f17090c0a0f1f]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos2468 : Checked
    (route true [4, 9, 0, 12, 3, 1, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01371f0f08091f0c0f081f0e]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2478 : Checked
    (route true [10, 8, 0, 9, 13, 11, 7, 12, 3, 1, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f17090f17080a1f1f080e2727090c1f27082f0a270e0d]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2768 : Checked
    (route true [10, 0, 9, 11, 6, 12, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e09173f090a17171f08091f0c2717080a0e1f3f270a091f0c1717170809170c0a2717082f0a0e0d,
    0x011f3727]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos2970 : Checked
    (route true [12, 3, 7, 9, 4, 6, 5, 10, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0c271f0a0e1f270827091f27080a171708171f08092727090a0c373f091f1f090a3f270a0c0e09,
    0x012f270a2f0837270a0a1f1f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos3151 : Checked
    (route true [11, 7, 12, 3, 1, 11, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f2f080a17271709080b0f170a090f0f08170a27170f0a0b0f1f0b0a080f0f0a090a]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos3226 : Checked
    (route true [0, 4, 5, 10, 9, 8, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f27092f27092f080b0d2f27092f27092f080b0a2f2709272f0b0a09]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos3478 : Checked
    (route true [11, 5, 9, 1, 7, 5, 9, 12, 3, 4, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5,
      9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x173f3f0b2f083f3f0b2f080c0d170a09372f0a080f173f370b3f370b0c2f080d170a09372f0a080b,
    0x010f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos3487 : Checked
    (route true [11, 5, 9, 1, 7, 5, 9, 12, 10, 4, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5,
      5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17373f0b373f0b0c2f080d170a09370f0a080f173f3f0b2f083f3f0b2f080c0d170a09372f0a080b,
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3548 : Checked
    (route true [8, 7, 5, 9, 12, 3, 11, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1,
      6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3979 : Checked
    (route true [0, 5, 5, 2, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f17082709]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4273 : Checked
    (route true [8, 3, 7, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2709371f17270a270b17271f080a1f0b080d09171f17270a08090c0d]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4304 : Checked
    (route true [7, 8, 3, 9, 4, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f17081f1f0809172f080b1f171708090c3f2f27082f08092737090b0f27090c0d1727090e]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos4502 : Checked
    (route true [8, 10, 11, 0, 9, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a090f17090e170f0817170a09170e0c0d1f1708370a1f1f0a0c1f271f08091f0f080c0d270e080a,
    0x0f0f17090a0f1f09080d1f0f080e1f170a1f170a09270f080e270f0817170a09370e0c1f170a2727,
    0x011f171f090a17370a08]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4567 : Checked
    (route true [5, 3, 8, 9, 4, 0, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x271f082727080a0c1f1f081f2f090a271f080c0e271f1f080a1f1f1f0a090c1f272708091f0c0e08,
    0x01372727080a]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4658 : Checked
    (route true [3, 1, 9, 11, 0, 12, 3, 8, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f091717090c0e081f2f081f0b1f1709270b0f1f081717080a0c1f17091f17090a1f27090c0e080d,
    0x012f1f0917270837092f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos4668 : Checked
    (route true [4, 9, 5, 3, 13, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f2f0909]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4972 : Checked
    (route true [0, 1, 7, 5, 5, 11, 3, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5153 : Checked
    (route true [11, 3, 9, 1, 7, 4, 3, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c2f080f0f0f09170a090f0f0f09170a090c2f080b0d170a093f080d170a173f2f08092f0d2f080d,
    0x01170f170f0f0f09170a090f0f0f09170a09]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos5271 : Checked
    (route true [11, 9, 1, 7, 10, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x0a092f080b172f0d0f17370d170a092f080b0c0d170a2f0809170a2f0d0f172f08170a091f0a080b,
    0x010f1717270d0d170a092708170a1f0d0f0f2f090f0a09170a080f17172f0d0f172f0d17]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos5306 : Checked
    (route true [3, 1, 9, 0, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f370f2f0d2f0b081f0a090f3f0f2f0d271f0a170a0c2f0b08270a090c270a]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos5383 : Checked
    (route true [7, 8, 10, 9, 4, 12, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x271f083f0b17170a271f09083f2f1f09080b0c2f2708370b090a1f17083f1f1708090a270e0e0d0c,
    0x0127171f0817090a0f0f080f090f0f08270b17090a0f0f081f17090a0e3f17092f0b]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos5563 : Checked
    (route true [6, 4, 5, 7, 3, 1, 9, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f27080f1f08090f1f08171f080f1f0827090b08270f09090a]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos5896 : Checked
    (route true [12, 7, 10, 1, 2, 11, 6, 5, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x2f0b272708270b0a3f2f080e1f2f082f0e2f27270809081f1f2708080b2f37083f0b0a1f17080e0c,
    0x01372f09272f081f27080908]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos6202 : Checked
    (route true [6, 12, 9, 10, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012737270a0b2f271708270a37082f0e0b1737270a0b0a092717170a171f093f0a2f0e0937080b0c]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos6244 : Checked
    (route true [11, 9, 7, 3, 1, 4, 6, 5, 3, 9, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f27082f0b1f270b0e27170b2f08270e0d]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
