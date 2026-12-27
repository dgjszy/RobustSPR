import SPR.N8.Atlas445.Pos158

/-!
# Kernel checks of 783 closed cells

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
theorem tilePos0075 : Checked
    (route true [7, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos0433 : Checked
    (route true [5, 7, 13, 3, 9, 4, 12, 8, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0b0c3f270b2f1f0e272f080b0c0a27170b170a2f0b1f271f0b083709271f0b0b371727080b0a0c09,
    0x012f171f080e170b272f081f17080e1f171f080e]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos0480 : Checked
    (route true [6, 9, 0, 5, 8, 10, 4, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0127270837172f09080b1f0e1f17080c]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos0604 : Checked
    (route true [0, 9, 1, 3, 6, 12, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f170e170b271f0b0c1f0f090e1f08172f0f0a0e270b17270b0f0f090b0c17082f2f0a0e0d]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos0646 : Checked
    (route true [5, 11, 8, 10, 5, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0a2f27091f0b1f17080a091f17081f0b170f081f0b1f1f0908090e0b1f17091f0f082f0e17080b0a,
    0x0f080b0c17170b0f1f0b0f0f0b090c0d1f270b0a0f170b0f0a081f0f0827091f0a0f080e2f17170b,
    0x01270f090f0f0817]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos0680 : Checked
    (route true [5, 0, 8, 2, 3, 4, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x081f2f1f0b0809271f090b0e371f2708270b27170909083f0b1f1f081f1f08090f2f082f090b0e0c,
    0x011f1f2f27091f09270b0e08170b2f2f1f0b2f2f090c]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos0921 : Checked
    (route true [2, 1, 7, 11, 9, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0f0f090a0f0f091717090a080c0f1f080f0f090a171f0a0f171f080a091f17092737090a080c0d0b,
    0x010f0f090f0f081f0a0c0f0f0a1f270a0f0f090f0f090a080c0d0f0f0f080a0f0f09]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos1794 : Checked
    (route true [8, 5, 7, 11, 2, 6, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x172709270b0a2f27082f08270c372f2f2708083f0c090b173f091f0c372f1f0a171f080c090b0a0e,
    0x012737270b09273f0c0b]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos1894 : Checked
    (route true [12, 9, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1717091f0908]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2062 : Checked
    (route true [6, 11, 12, 7, 2, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x013f1f08270927170f081709080f0f0809372f0817090a0b]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos2264 : Checked
    (route true [11, 5, 8, 10, 11, 6, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f171708080f1f0a0f0f08080f0f080b1f17080f0f080f1f080b090e0a]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos2419 : Checked
    (route true [9, 4, 6, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080d091f0c1737092f1f08271f0837082f0d090a0f27090c2f1f2f090a081f2f090d0b2f17080e09,
    0x01272f271f17080a1f1f0a081f17]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos2584 : Checked
    (route true [0, 13, 2, 4, 3, 12, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a17170f0809270e170f080f0e0a0c1f272f0809270e1f0f080f0e0a173f091f0f080a270e0c0d0b,
    0x0137170a2f170a0c1f0f081f0a1f0e0d0f0f0f0809170f080e0f0f080f0e]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos2959 : Checked
    (route true [1, 5, 10, 7, 9, 4, 6, 12, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0a17090a0c0f0f080f27080b0f1708091f0f17080b0a3f1f0a2f1f09090f17080f0f08090a0c0e,
    0x01270f0f080b0f17080a0f0f080f2f080b0f1f080927]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3601 : Checked
    (route true [0, 10, 2, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2709]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos3726 : Checked
    (route true [10, 4, 9, 1, 7, 10, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d170a2f080937080f17370d170a2f080937080b0c0d170a093f0f0a080d170a0f3f092f082f0d0d,
    0x01170f170f172f0d170a2f08092f080f17370d170a2f080937080b0f1737]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos3894 : Checked
    (route true [10, 5, 9, 12, 9, 7, 1, 4, 10, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f17172f0d172f0d0c27080d170a0937080f17172f0d172f0d0c27080d170a2f08090c]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4315 : Checked
    (route true [12, 0, 10, 1, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a170f092f0a0e1717080f0f081f0a0b171f08091717090e0f0f081f0a0f0f08091f17080e0a0c,
    0x011f0f0a0f090f0f080f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos4358 : Checked
    (route true [4, 5, 7, 10, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x271708270a080b092f2f092f1f0a2f1f08080b27170a371f0a1f1f09080b090a171f092f17080a0e,
    0x01270f083f0a1f27092f17080a2f270a080b1f1f091f0f080a2727091717090a]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4700 : Checked
    (route true [12, 10, 1, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090f0f0a0f090a0c0f0f0a0f091f0f0a0a170f0f080b0f1f080a0f0f08090f0f08270a1f090a0c08,
    0x010f0f090f0f080a17170a0f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos4718 : Checked
    (route true [1, 2, 11, 0, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f08170a2f0f0a0b]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4799 : Checked
    (route true [10, 8, 2, 11, 0, 5, 8, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f170a272f081f2f080a0c372f0a1f270a0c0e0827271f080a27271f080a0e1f3f0a1f270a0e080d,
    0x011717080f0f080a1f170a3f2f0a0c0e]) (n := 100)
  decide +kernel

/-- 52 leaves below the indicated path. -/
theorem tilePos4856 : Checked
    (route true [12, 3, 9, 8, 6, 11, 12, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080b0f0f080a09170f081f1f081f1708080b1f2f1f080b0a2717092f1f090837171f080b0a090c08,
    0x0f0a09171709171f080a172708270a09080c1717080f17081f0f09080b0f0f081717080b0a170f0f,
    0x01270f090f2f080a1f0f090f0f080a0f0f0a090817170a17]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos4877 : Checked
    (route true [9, 4, 0, 5, 8, 3, 6, 11, 12, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1717082f37091f0d090a]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos4907 : Checked
    (route true [2, 7, 12, 10, 1, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f081f27081f0f08080f0f080a0f090c]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos4921 : Checked
    (route true [11, 3, 5, 8, 2, 6, 4, 12, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f0a27082f1f0f080b0a2f3f0b1727090a0e]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5228 : Checked
    (route true [12, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5420 : Checked
    (route true [3, 7, 9, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17080a0c1f0b09172709080c2f1f081f082f17082f2f09270b2f2f092f0b09271f09080a0c090d0d,
    0x01172f27170817271717]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos5611 : Checked
    (route true [12, 3, 8, 11, 0, 5, 3, 1, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f17170f0b08090f0f080f0f081f1f0e08090a1717080f1708171708080f1708170f08080a090c0e,
    0x010f17090f0f081f0b170f17080f17080a090c0e]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos5912 : Checked
    (route true [9, 4, 0, 12, 1, 9, 6, 10, 11, 13, 5, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012f2708271f27080e170b2f1f2708370e092f0b082f370e270b2f1f0c1f0b080d09]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos6361 : Checked
    (route true [2, 13, 11, 5, 0, 3, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a0b1f1f08270a2f370b2f170a1f0e0c2f1f0a1f27090c270e0d0b091f1f0a2f37270a091f0e0b08,
    0x01273f2f]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos6367 : Checked
    (route true [2, 13, 11, 12, 0, 3, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012717083f2f0b0b2f170a3f270b1f27080e0b091f170a1f0f081f0a2717080e0b08]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos6435 : Checked
    (route true [11, 13, 5, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x170a270b090d3f2f090b272f092f1f081f17080a0e2f170a0b0817371f0b270b271f080f0b090e0a,
    0x01170f080f0f080a1f0f0a092f270a1f271f0a090c1f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos6718 : Checked
    (route true [11, 12, 3, 1, 0, 2, 4, 5, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f270a37270a0e270b]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos6774 : Checked
    (route true [7, 4, 13, 5, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0a0f170917170909371f27080b0a080f17090f0f090a0c0d092f1f1f0a09171f082f09370a090a0b,
    0x37272f09090a1f2f270a090f1f080f1f080a0f17090f17090a080f17080f17080a0c0f17090f1709,
    0x011f17080f0f09171f080a09]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6858 : Checked
    (route true [10, 0, 2, 4, 13, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x011f17081f081f17080a0f1f0f08090f1f090a1f170f082f0a09171f170a09270c0a0d0e]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
