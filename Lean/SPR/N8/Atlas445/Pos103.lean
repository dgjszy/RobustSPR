import SPR.N8.Atlas445.Pos097

/-!
# Kernel checks of 733 closed cells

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
theorem tilePos0021 : Checked
    (route true [7, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos0032 : Checked
    (route true [9, 11, 5, 1, 0, 9, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3,
      1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0315 : Checked
    (route true [6, 8, 7, 10, 5, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos0432 : Checked
    (route true [0, 13, 3, 9, 4, 12, 8, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x27092f0f080e2f17081f171f080b37080e0b0c0d173f0b1f0f082717090b1f0f081f1f090b0d0c0a,
    0x080e1f17080b170f091f09270f080e170f082f1f080f080e0b0c272f0f080e1f2f0f080e0b1f0f08,
    0x011f170f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos0497 : Checked
    (route true [2, 4, 5, 0, 8, 10, 11, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f2f0b2f093f2f0b0b2727092f2f0b37092f0e0b0e]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos1004 : Checked
    (route true [1, 7, 0, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012f3f0f080b1f0a]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1278 : Checked
    (route true [10, 2, 13, 4, 12, 8, 10, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x27080e1f2709370a1f0e0c09272f2f082f0a092f0e0d2f2717080b2f0a3f1f0a0c2f17080d270e08,
    0x01372f0a170e270c1f27083709370a27]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1366 : Checked
    (route true [6, 12, 8, 0, 3, 9, 11, 13, 7, 5, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01170f082f092f0e1717082f090a2f1f080c]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1463 : Checked
    (route true [7, 3, 1, 11, 13, 9, 12, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f2f081727080e170b1f1f2709081f2f090c2737090e0d]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos1538 : Checked
    (route true [11, 5, 0, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x081708272f081f080a092f1708270917080b2717082f17081f090a170e1708170f081f0917080b0e,
    0x01271f0817081f2717080a1f0817270a17080e0c1f17082f17081f0f080e0c0d1717]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos1555 : Checked
    (route true [1, 0, 2, 10, 13, 4, 5, 7, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f370a2709]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1714 : Checked
    (route true [7, 12, 8, 10, 11, 7, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f17090c373717091f0b0a3f2f090c0e]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2660 : Checked
    (route true [2, 13, 11, 7, 5, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0a1f0e0c1f1f0a2f2f090e1f27081f27080a1f27090e0c0b1f1f0a272f0a0b0d17170a27090908,
    0x0137270a17170a2f09171f0a0d0b2f17090937270a171f08]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2703 : Checked
    (route true [4, 9, 0, 5, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f091f170909]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos2915 : Checked
    (route true [5, 3, 7, 2, 4, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01373709170a272717080b270a271f0a0c0e1727082f270b2f1f090c2f0a0e09]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos2940 : Checked
    (route true [12, 10, 7, 9, 11, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x091f0f080a371f1708370a09272f2708090a0c0e172708370a37170a271f0a1f091f2f080a0c0e09,
    0x0127170a2f1f091f081f27090a0c1f2f]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos3120 : Checked
    (route true [9, 1, 4, 6, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117170f080a3f082f1f270909171f1f2f080b092708170c0817370a1f080d0b270e]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3174 : Checked
    (route true [6, 11, 5, 3, 5, 9, 7, 1, 6, 4, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0d090c09271f2f09090b2f1f17270d091f17270d090c09271f2709090b0a2f0809371f09080d,
    0x011f2f2f092f083f1f080b372f09370b2f080a2f27172f0d0927]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3374 : Checked
    (route true [2, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717370d1717270d090b1f080d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3464 : Checked
    (route true [13, 11, 10, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3766 : Checked
    (route true [0, 5, 9, 12, 3, 4, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f2f0a]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3811 : Checked
    (route true [0, 5, 9, 12, 10, 11, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f270a]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos4071 : Checked
    (route true [10, 8, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0809272f090f2f0a09171f091f170909080d0c272f0a0f170a170f0809171709170f09090d0c080a,
    0x010f0f0f090a170f0a1f1709271f0809272f1f080a080d17170a1717]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos4110 : Checked
    (route true [9, 13, 4, 12, 7, 10, 1, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e171f090837370a2f1f082717080a1f0e0c27270a080b170f08170f080a1f170a1f1709080b090d,
    0x012717082f0a272709082f17091f0f090a271f082f0a080b1f170a0f0f08170a0b0937370a27]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4184 : Checked
    (route true [11, 6, 5, 3, 1, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f1f1f080d081f1f2f0d2f080d091f2f2f0d1f0e0d2727080b2717082f0b08372f0a2f0f080b090a,
    0x0127273f0d271f080b0d]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos4228 : Checked
    (route true [7, 9, 4, 5, 3, 1, 7, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f1f0b2f0a1f0c1f2f2f2f08270a09270c171708270a170b270c0b0d090d]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos4683 : Checked
    (route true [12, 0, 8, 3, 6, 9, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17090a1f37090e080d092f271f0e081f171f1f092f090d08090b17170837371f1f08080a1f0c090c,
    0x011f1f082f0e37270b1f17080e08171f08171f082f0908171f081f17090a171f081f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4810 : Checked
    (route true [10, 8, 2, 4, 0, 12, 8, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0a171f090e171708270a1f2f090e08171f081717080a1f27090e1f27081f1f080a271f0a0e080d,
    0x0127]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5160 : Checked
    (route true [11, 3, 9, 1, 7, 11, 3, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a090c0f0f0f09170a090f0f0f09170a090c0b0d2f08170a0937080d170a173f2f08092f0d2f080d,
    0x01170f170f0f0f09170a090f0f0f0917]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5162 : Checked
    (route true [11, 10, 9, 1, 7, 11, 3, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a090c0f0f0f09170a090f0f0f09170a090c0b2f080d170a093f080d170a173f2f082f0d2f08090d,
    0x01170f170f0f0f09170a090f0f0f0917]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5247 : Checked
    (route true [2, 1, 7, 3, 4, 1, 9, 7, 3, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717270d0d]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos5524 : Checked
    (route true [12, 0, 3, 1, 9, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012717081f2f1f08090b0f1f081708370f0917080b1f3f0817091f0f08080a09]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5591 : Checked
    (route true [0, 12, 3, 1, 2, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08170f080a0e0d0b1f1f1708090c1f0f1708170a0b1709170f09080927171f091f0a0b27090f080a,
    0x01172f092f171f08090f0f08170a0f0f0817]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos5698 : Checked
    (route true [7, 1, 2, 4, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f090a0c0f0f081f0b0f0f08091f2f0b0f0f08090a1f1709170f090a0c171709170f090a0e0d0b,
    0x012717091717090a1f17083709170f081f090a0d2f170817091f170927090a0f0f09]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos6108 : Checked
    (route true [2, 1, 10, 11, 13, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0a1f0b170f082f1f0b091f0f080a1f1f0a0b1f170b1f171f08270a0e092f0f080a2f270a0b0d080c,
    0x01171f081f170908170a170b270f0f0837091f1709170b0d0e3f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6592 : Checked
    (route true [11, 12, 10, 1, 0, 9, 11, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0f0f090b092f171f090b171f09271f0a0b09080a1f1f170b09171f091f1f0f080b09171f09080a0e,
    0x012f1727081f0b0917270927]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
