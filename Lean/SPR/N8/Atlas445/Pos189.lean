import SPR.N8.Atlas445.Pos183

/-!
# Kernel checks of 854 closed cells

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
theorem tilePos0097 : Checked
    (route true [8, 0, 2, 11, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5,
      4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 59 leaves below the indicated path. -/
theorem tilePos0242 : Checked
    (route true [2, 4, 5, 0, 1, 2, 4, 5, 0, 1, 5, 0, 1, 1, 0, 5, 1, 2, 11, 3, 1, 0, 5, 4, 3, 2,
      1]) := by
  apply checked (s := stream [
    0x0f0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0c0d0908,
    0x0f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0f0f0f0f0f09090f0f0f09090a0f0f0f09090f,
    0x010f0f0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080f0f0f0f0f0909]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos0775 : Checked
    (route true [1, 4, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x010f0f08370d0f0a2f0f0f08080f0f080a2f0f0a1f08170e0c170a2727080d0b1f09271f17080d08]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos0902 : Checked
    (route true [2, 11, 2, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f2f09172f27093f0d1f0a0f080b091708]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos0942 : Checked
    (route true [2, 8, 7, 12, 10, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01271f091f27080c]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos0957 : Checked
    (route true [13, 4, 12, 3, 9, 13, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012f0f0a1f0927170b0b170a]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos1013 : Checked
    (route true [13, 12, 9, 3, 8, 7, 0, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0f09170a0c0b27170b091f0f080a270f08271f271708090e0b2f0a270f081f170827090b170a090c,
    0x011f1f09170f080f]) (n := 100)
  decide +kernel

/-- 61 leaves below the indicated path. -/
theorem tilePos1141 : Checked
    (route true [9, 5, 1, 0, 11, 9, 1, 5, 0, 4, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1,
      0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f0f090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos1403 : Checked
    (route true [8, 10, 11, 13, 0, 5, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x271f09170e092f0f08170e080b2717080c0a27270a0e272f2f08273717081f0e0b0a09270c270e0d,
    0x012f271f081f0e2717081f0e0b270c091f1f17080927082f270a]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos1497 : Checked
    (route true [0, 10, 9, 13, 4, 12, 0, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0e]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos1534 : Checked
    (route true [1, 10, 13, 4, 5, 0, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f080e27091f17081717080a27092f27080e0c1f27081f1f08170f080e0c2f090d270f092f0d080a,
    0x011717080f0f080e2727081717080b1f1f080e0c1f27082f090d1f0f091f0d081717080f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos1620 : Checked
    (route true [12, 1, 7, 10, 13, 2, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e0a0f170817092f170917090b0f1f080f170817090b0e170f0f080b0f1708091f0f2f080b0e0a0c,
    0x01170f091f0b0f17080f2f080b0e171f0b170f17080b]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos1688 : Checked
    (route true [4, 0, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x170e2f0d090b1f0c1f1f092717090a170f081f0b1f09170f09081f1f081f09170f09080d0b270c09,
    0x011f271f08092f1f2709]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos2002 : Checked
    (route true [1, 6, 10, 5, 2, 4, 0, 8, 12, 10, 11, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012727172708170b0c1f0a08]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos2010 : Checked
    (route true [3, 1, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f08081f0a170b080917170f0808171f09090f2f09081f1f270f0b0a080f1f0b0937270b080d0a0c,
    0x01170f0f0817090a0f0f0f0808080f0f0f0f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos2226 : Checked
    (route true [13, 10, 0, 1, 11, 9, 6, 5, 10, 8, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171f08370f0f080f0f080c090a2f173f080c170f0f08170b09170f1708270f0f080b08090c0a0d]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos2446 : Checked
    (route true [12, 3, 1, 2, 11, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x372f0a080b2f370a0d271f0827082f0d092f3727082f0a0e1f090a0c27170827092717080a270808,
    0x011f1f0a37082f0d3f092727080a271f0a2f1f08081f17082f0a]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos2744 : Checked
    (route true [2, 7, 5, 10, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f08273f08370a0b272f08091f17090c]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos2898 : Checked
    (route true [1, 9, 4, 7, 12, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01270f091f1f0a1f0908]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3297 : Checked
    (route true [2, 1, 7, 6, 11, 3, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f27082f0b0d]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos3491 : Checked
    (route true [5, 3, 11, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f3f2f0d2f081717090a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4272 : Checked
    (route true [12, 1, 3, 7, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos4414 : Checked
    (route true [13, 4, 5, 10, 8, 0, 2, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a0b2f170a1f1f091f2f080a0b09082f1f0a172f081f0a093f27170a0b1717091f170a0b09080a,
    0x01171f09271f0a0b1f1f091f170a0b091f170a171f091f27]) (n := 100)
  decide +kernel

/-- 49 leaves below the indicated path. -/
theorem tilePos4481 : Checked
    (route true [7, 9, 3, 8, 11, 0, 2, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080b1f27090a1f1f0f080b2f17090a091727090e1f0f08370a1f2f09270f080a09270f080e0c0d,
    0x0f080f0a090d1717090e170f081f0a0f0f08170a091f0f082f0a170f08270a090d1717090e0c1f2f,
    0x01170f082f0a0f0f0a091f2709170f080a0f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4645 : Checked
    (route true [1, 11, 2, 0, 5, 3, 8, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09270a081f1f081f0a3f1f080e0d1f27081f0a171f082709370a082f1f1f090e271f09270a080d0b,
    0x01171f081f0a1f17]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos4858 : Checked
    (route true [2, 13, 11, 12, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a1f0f17080b1f17090a0f1708170a090e1f2f08270a1f37091f2f080a3717093f0a090e0c0b0d,
    0x271717081f0a0e1f17090f1708170a0f0f08170a090e0c0b2f170f091f0a0e1f0f1709270a0e0c37,
    0x0137]) (n := 100)
  decide +kernel

/-- 73 leaves below the indicated path. -/
theorem tilePos4900 : Checked
    (route true [9, 0, 1, 9, 4, 0, 5, 10, 1, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f090f0f0908170a0d090f0f0f0f17090f0f090b0f17090f0f090b080d170a0d090c270a090e0b,
    0x0f0f0f08090d0f0f0f0f08090d0c0f0f090f0f0f0f08090d0c0b170a0d0809270a090d0c170f0f0f,
    0x1f0a090e0f0f0f08080f0f090f0a0f0f0f0f09090f0f0f09090c0f0f090f0f0f09090c0b170a0f0f,
    0x011f0f0f0f17090f0f090b170a0f0f17090f0f090b0f0a0d0809]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos5273 : Checked
    (route true [0, 3, 11, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f2f0f0f270d09080f2f3f2f0b08090c2f3f080b270a09370a]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5332 : Checked
    (route true [0, 4, 3, 9, 1, 7, 3, 11, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x010f272f0809270a]) (n := 100)
  decide +kernel

/-- 49 leaves below the indicated path. -/
theorem tilePos5521 : Checked
    (route true [5, 8, 7, 2, 13, 11, 5, 0, 3, 1, 9, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a17170f0809170f090a0f080e1f270f080f0f080f080b0937170f08090f080a17170f08090e0c0b,
    0x17170f08090c171f081f0f090f0f08081f0f090f0f08080b09272f0f080b1f0f0f080b0f0f080809,
    0x01170f0f08090f081f0f080f080a171f090e]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5622 : Checked
    (route true [9, 5, 0, 10, 1, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17081f1708080d090e0b1f27083709171709081f17371727080b0d083709171709270f0809080b09,
    0x01371f1f08270e0917172f08091f270f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos5891 : Checked
    (route true [2, 4, 6, 5, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x1f083f0b0a370c2727080d173f17080b170c170d081f0e2f2f09370e2f1f270808170e2f0c080b09,
    0x01273f0b2f27081f27080b1f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos6014 : Checked
    (route true [8, 2, 12, 4, 0, 6, 1, 9, 11, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01372f37270a092f3f370a090d0c2f0b0f0b]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6569 : Checked
    (route true [7, 2, 4, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x270c172f09171f090a372f0a0d2f1f270809270c1717093f0b1727080c0a2f1f270a091f0c0d0b09,
    0x011f1f0a2f0f1f090a0b270d]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos6626 : Checked
    (route true [9, 4, 6, 3, 12, 0, 2, 4, 13, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x272f0a0e1f1f08171f0a27270a0e0c092f2717080a0d272708272f37090c0d0b17170a370b2f0d08,
    0x011f270a]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6805 : Checked
    (route true [10, 1, 0, 11, 5, 9, 1, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x170a0e0f0f090f0f090a0f0f09170f080a0e0c0d1717091f170a0c17170a27170a1f170a0e0c0d0a,
    0x010f0f08170a17170a27170a0e0c0f2708170a27]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
