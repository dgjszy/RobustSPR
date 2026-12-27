import SPR.N8.Atlas445.Pos125

/-!
# Kernel checks of 730 closed cells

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

/-- 37 leaves below the indicated path. -/
theorem tilePos0350 : Checked
    (route true [0, 5, 1, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x2f0f080e0d1f17092f0c170f09270c0d0a27270e0917080b271f090c370e1f171f0e0b1f0c170e0a,
    0x011f2f09170a170e271f0809170817170b2717080c27081717090e27171f0c0b1f08]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos0414 : Checked
    (route true [12, 0, 1, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0a17270b0f0f080f0e1f1f0e1f080d2f0f080a0c0f0f08090b1f080f1f270c0b0e1f171f0b0b0a0c,
    0x011f270b270e3f0a0f0f080f0e17]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos0875 : Checked
    (route true [10, 9, 1, 7, 11, 9, 7, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1f091f17090a080c2717270909171f090a0f27091f0a273709171f090a0b082f2f3f1f0a08090c0d,
    0x010f170b0f0f090a1717090f0f090a27]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos0983 : Checked
    (route true [11, 3, 1, 9, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1708170f170f0f0b090c0f3717172f0d0f080d090c0b0f0f17090b0a17080d0f08090d0d0f0f0908,
    0x011f1f2f2f1f080b2708]) (n := 100)
  decide +kernel

/-- 49 leaves below the indicated path. -/
theorem tilePos0988 : Checked
    (route true [4, 12, 3, 0, 8, 9, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1f1f082f0a0e0d080c0b2f1f081f171708270a0c0b0a0f0f082708170f0f08170a0c0b0f1f0b0a09,
    0x081f0f0a08171f081f0a0f0f0b270a1f1708270a0e0d0f0f0b270a0f17081f0a0e27370b1717080a,
    0x010f1708171708170a1f1f081f0a080c171f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1213 : Checked
    (route true [8, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos1217 : Checked
    (route true [12, 0, 1, 9, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0f08081f0a170b]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos1356 : Checked
    (route true [12, 8, 7, 3, 9, 11, 13, 0, 5, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0808090b2f0f082f09170827170e171708091f080b0a1f170f08091f0e2f080c1717090f08170c0e,
    0x011f0f08170e170f082f0d092708170f08170e2f1f0e1f0f]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos1504 : Checked
    (route true [1, 3, 9, 13, 4, 5, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f273f17090c08]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1877 : Checked
    (route true [4, 6, 10, 7, 9, 5, 1, 6, 5, 10, 7, 4, 5, 9, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x170a27081f0d170a2f08091717172f0d0d0f0b170a09270d2f08170a0c170a0f0b092f2708080e09,
    0x010f17081f1f1f17171f0d0d0f0b]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos2127 : Checked
    (route true [11, 5, 7, 2, 1, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0c080f0f0f08080a0f0f08092f0f0f0f08080a17090b0f2f080f0f080a170917170f080817090b0e,
    0x010f170f0f080f17080e]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos2221 : Checked
    (route true [5, 7, 11, 2, 6, 5, 10, 8, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b170a1f0b0f2f0817090f170817090c17272717090c080b1f270f09083f270f0a0c2f090b0a0e09,
    0x012f1f08170f080a1f0b1f0f17081f0c0927170827080a171f08370f17082f0b090a0b0e3f17]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos2352 : Checked
    (route true [7, 8, 5, 10, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b1f272708171708270809172708171f1f0808091f1f1f08270827270a090d270b080a0d170b0c0d,
    0x011f171f0827080f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos2556 : Checked
    (route true [2, 13, 4, 3, 7, 12, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1708170e1f17080f0a170e0c171f080f0a0f0f080e1717081709170a0f0f080e0c0d0b3f0f0e0908,
    0x012f0f090f17081f0a0b37170a3f170a37090b0d2f0f09091f1f08170a1f0e2f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos2755 : Checked
    (route true [12, 3, 7, 11, 9, 6, 5, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09083f0f1f08090d0b2727080c271f09171f0827090b2727080c0a1f171708091f0c273f090a0e09,
    0x01372f17080a270c271f080e3717270809172f08273f]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2991 : Checked
    (route true [11, 0, 5, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01172f0a0f170827171f08090a0c271f080b2f3709170f1f08170b1f0f08080c0a09]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos3306 : Checked
    (route true [4, 3, 5, 9, 12, 9, 1, 7, 6, 4, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6,
      7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a093f080f173f0d170a3708090c0f3f2f08170a0937080f17370d170a2f08090c0b0d170a3f0809,
    0x010f170f173f0d17]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3328 : Checked
    (route true [2, 12, 10, 11, 9, 1, 7, 6, 11, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6,
      7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos3654 : Checked
    (route true [4, 5, 9, 1, 7, 5, 9, 12, 3, 4, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5,
      1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f173f3f0b3f3f0b0c2f080d170a093f080f173f3f0c2f080d170a093f080b]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos3740 : Checked
    (route true [2, 1, 7, 10, 4, 1, 9, 1, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717092f0d1717092f0d0c27080d]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos3930 : Checked
    (route true [4, 9, 7, 1, 10, 1, 9, 6, 11, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a0937080d170a3f0d170f173f172f0d0b3f172f0d0b0c2f080d170a093f080d170a3f27080d0b,
    0x01170f17172f0d172f0d0c0d2f08]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos4113 : Checked
    (route true [6, 4, 12, 0, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1708]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos4197 : Checked
    (route true [6, 12, 10, 1, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x092f270a0b171f0908270e2717090f0f0a0b1f1f09080937271f090b1f082f170f090b2f08090a0c,
    0x01170f0a370b1f370b080f0f08170b09270f080f0f0a0b0f0f0a090a272f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos4242 : Checked
    (route true [12, 7, 9, 11, 5, 10, 1, 7, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f0a270b]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos4331 : Checked
    (route true [6, 4, 12, 0, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f082f1f1f0808091f0e271f08171708171708090b1f0e0a]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4681 : Checked
    (route true [3, 11, 5, 0, 8, 3, 6, 9, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f082f08271f17091f27080e08372f09272f09370e2f0c080d09]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4791 : Checked
    (route true [12, 3, 1, 2, 4, 0, 5, 8, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f370a37171708090c0e171f081727080a2717092717090a0c1f17091f17090a1f1f1f08090c0e08,
    0x011717080f1f080a]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos4798 : Checked
    (route true [3, 8, 2, 11, 0, 5, 8, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x081f0f1708090a0c0e082f2f2f080a1f3f0a1f17081f27090a0c0e1f1f1f080a272f1f080a0e080d,
    0x012f0f17080a171f0a1f27081f17090a0c0e171f0a1f1f082f1f2708080a0c2f171f080a2f27]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5275 : Checked
    (route true [0, 3, 4, 9, 1, 7, 3, 11, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f2f081f0a092f0a]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos5582 : Checked
    (route true [4, 9, 0, 5, 3, 1, 2, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717091f37091717092f09171f090e1f080d0b1f0f0f081f0e0b091708]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos5623 : Checked
    (route true [12, 0, 10, 1, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f17093f2f1f08090e171f09171708090a3f08]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5902 : Checked
    (route true [12, 7, 1, 9, 11, 6, 5, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x080a1f0b2727080e1f17083f2727080809272f092f0e2f272708270c0908271f090b0a1f17080e0c,
    0x013f2f3f1f0e09081f2f27090d3f2f0c1f1f27080d2f0e09]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos5970 : Checked
    (route true [4, 12, 0, 6, 9, 1, 10, 4, 13, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012f1f17081f17081727080b1f0c0a09]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6180 : Checked
    (route true [5, 9, 3, 8, 11, 6, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f270a1f1f0a271f082f0a0b09271f1f0a0b08270e2f2f271f0a0b2f17080809170e0c]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos6369 : Checked
    (route true [6, 4, 5, 7, 3, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012727270a09]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6455 : Checked
    (route true [9, 4, 6, 12, 10, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f1f090e090b2f37270a0937270a1f1f081717080a2f1f0a0e090b0d172f09371f0a172f090e0b08,
    0x012727170a092f1f0a2f170a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
