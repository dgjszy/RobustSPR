import SPR.N8.Atlas445.Pos076

/-!
# Kernel checks of 757 closed cells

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
theorem tilePos0295 : Checked
    (route true [0, 11, 3, 2, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos0304 : Checked
    (route true [0, 9, 1, 3, 5, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x17081f1708170c17080d0e0b0f1717080d17081f0a270b090f17091f091f0f0f09090b0c270d0f0e,
    0x011f1f17090e17081f0f1f090e0d1717090f17090e1f080c1f0f1f0d0e1717090c0a1f2f27270b0a]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos0692 : Checked
    (route true [3, 13, 11, 5, 9, 0, 8, 10, 4, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x08271f090b0c081f170b1f1f0b370b2f1f0b1f0f1f080b0e0c080d0a3f1f0f090f1f080a370b0809,
    0x011f2717091f17090c37170b3f270e0c0d270b08170f0b0f27082f0b171f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1030 : Checked
    (route true [0, 2, 1, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1146 : Checked
    (route true [12, 0, 4, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos1441 : Checked
    (route true [12, 1, 7, 3, 11, 2, 13, 5, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x271f092f0b08271f2709080c3f1f0917271709080b37271f09080c0a2f272709083727092f0c0a0e,
    0x012f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1512 : Checked
    (route true [11, 12, 8, 0, 10, 9, 13, 4, 5, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x01271f2f0b083709273f0b1f090a17170827092f0e1f170827090a0e]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos1619 : Checked
    (route true [5, 1, 7, 10, 13, 2, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x093f2f090e0a171f0837091f1727081f09080b2f271f090b0e1f17091f1f0f09080b1f1f090e0a0c,
    0x011f0f0a17090f2f080b1727081f17090b0e171f0b27]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2281 : Checked
    (route true [4, 5, 0, 8, 2, 10, 4, 5, 0, 8, 6, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171f081f270908171f080f1708090a172708172f081f170909080b272f09271f1f09080b0e]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos2316 : Checked
    (route true [3, 6, 12, 4, 8, 5, 0, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01173708171f081f1f092f1f080f082f0b080c09]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2395 : Checked
    (route true [1, 4, 3, 7, 12, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f370a2f0b370a]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos2399 : Checked
    (route true [5, 10, 8, 4, 3, 7, 12, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09171f090c1f17082f091f0e1f170a1f170a081f270a0d0b270c27090a17170f0809270f080a0e08,
    0x011f1f0827092f2f0a1f090a0f1f090f17090a0e271f37080a2f0d0f270a]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos2435 : Checked
    (route true [2, 7, 12, 3, 1, 2, 4, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272708272727080e0b171f08091f17090c]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2798 : Checked
    (route true [0, 5, 3, 2, 1, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f170a270d2f09170817091f0f0e1f090f090a2f17090f09170f091f0e0a0c0f08]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos3005 : Checked
    (route true [13, 5, 10, 2, 8, 4, 0, 12, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f170a27081f1708370a1f1f170808172f080a090c]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos3012 : Checked
    (route true [13, 2, 4, 7, 12, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a170917172708081f09173f0817090a0d0c08270f2f0817270a37372f0b0a0f2f08090c0d080b,
    0x0137270a0f17080f17080a0f0f080f0f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos3054 : Checked
    (route true [4, 13, 5, 3, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0837090c0a272f1f1708090a08171f1f080a0f270a080d271f0827371f1708080e3f1f080d0c0b09,
    0x011f1708271f1f091f080a0e1f17080b1f1f0f080e2f0b0d37171f081f37]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos3079 : Checked
    (route true [3, 0, 2, 4, 6, 12, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a1f1717082727080b091f1f0f17080b090a0c1f1f1f08270e091f2f2f08090a1f27270a090c0e0d,
    0x080a2717081f080f0f0f08090a0c170f0817080f1f090a2f2f0a270f080a0c0e271f091f081f3709,
    0x010f0f080f0f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos3586 : Checked
    (route true [3, 13, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f271f092727082f271f092f08271f08090d0e0a272709172f09271f082f08090a0c0d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3948 : Checked
    (route true [12, 1, 6, 4, 10, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4149 : Checked
    (route true [0, 1, 3, 9, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09271f081f1708081f17080e3f1f1f08080b2f2f0827270808090a1f1f270a090e0c273f2f090a0d,
    0x011f1f082727081f1f0808171708090a37272f090a170e0e3f3f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos4383 : Checked
    (route true [6, 5, 4, 7, 8, 10, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127171f090a]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4462 : Checked
    (route true [4, 0, 9, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0d17081f1f0a1f17081f1f090a091f0f083f0a0c172f090d2717081f17080a080b0f1f090e0a09,
    0x010f270f080a1f2f091717170a09]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos4647 : Checked
    (route true [4, 9, 0, 5, 3, 8, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717082717082f0809270c]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4872 : Checked
    (route true [13, 4, 12, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f171709090a3f172f0909171f0817170a171f080f1f080a090e0a0f3f092727171f080a090a0d0b,
    0x010f0f17080a]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos5039 : Checked
    (route true [3, 4, 9, 1, 7, 10, 4, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08170a0937080f173f0d2f08170a0937080b0c0d170a093f0f0a080d170a173f170a270d2f08090d,
    0x01170f170f17370d2f08170a0937080f173f0d2f08170a0937080b0f17370d2f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos5085 : Checked
    (route true [11, 10, 9, 1, 7, 11, 10, 1, 9, 1, 7, 3, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c37080f0f0f09170a090f0f0f09170a090c2f080b0d170a093f080d170a17372f08092f0d2f080d,
    0x01170f170f0f0f09170a090f17370d1708170a09]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5201 : Checked
    (route true [4, 3, 9, 1, 7, 4, 3, 9, 1, 7, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a090c0f0f0f09170a090f0f0f09170a090c0b0d2708170a092f080d170a0f3f092f082f0d2f080d,
    0x01170f170f0f0f09170a090f0f0f0917]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5328 : Checked
    (route true [11, 9, 1, 7, 10, 4, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x0a080f1717270d172f0d0b17270d172f0d27080b0c0d170a092f08170a270d0f172f08091f0a080b,
    0x010f17171f0d0d092708170a170d0f3f0917]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos5832 : Checked
    (route true [4, 2, 12, 10, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f172f08270a0b1f2709370a0f0f09171f09081f27090a0f0f0817092f2f080a090b0e]) (n := 100)
  decide +kernel

/-- 60 leaves below the indicated path. -/
theorem tilePos5849 : Checked
    (route true [8, 2, 5, 4, 8, 3, 0, 6, 7, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0f09170f0a17090a0f0f080f0a170b170f0f080b27090a1717081f0b0f0f0817090a0e0d0c0b08,
    0x0f0f080f0a0f0f08170a0f0f080a0f0f080f0a17091717080e0f0f08170a0a0d0c1f0f0f080a0f17,
    0x010f0f0a0f0f0a0f09170f090a0c171f080f0f080f0f0a0a0f0f080f0f0a0a170f0a2f0b0e0d0c0b]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos5892 : Checked
    (route true [9, 4, 6, 5, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x011f271f082f272708090a1f1f080d2f0c1f2f17080b170d081f0e09]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos5971 : Checked
    (route true [11, 12, 0, 6, 9, 1, 10, 4, 13, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x1f370e1f0b371727090e370b0d27170b27170b270c0e2f2f0b2f2f0a1f0c0e0d08171f3f0c080b0a,
    0x012f1f3f0e37370e3f0b0809]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos5973 : Checked
    (route true [13, 9, 1, 10, 4, 13, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012f1f2f1f170b0a092f3f170b1f1f080a090d0e170b]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos6279 : Checked
    (route true [11, 12, 3, 9, 1, 7, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x010f170b0f0a0f1f080f270b0f1f080a0c08]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos6582 : Checked
    (route true [4, 12, 3, 8, 0, 2, 11, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f1727081f0b092727270a091f2f0a373f0b09080a2f1f0f08270b09371f1f0b090f1f09080a0e]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos6756 : Checked
    (route true [8, 10, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x010f0f2f0a170f0a1f170a371f0a080c0a09270d]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
