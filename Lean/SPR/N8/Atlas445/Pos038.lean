import SPR.N8.Atlas445.Pos032

/-!
# Kernel checks of 789 closed cells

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
theorem tilePos0179 : Checked
    (route true [9, 5, 0, 4, 9, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0233 : Checked
    (route true [8, 11, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos0332 : Checked
    (route true [3, 11, 13, 5, 2, 8, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f2f08371f1f0827271f17080e090c08371f17081f171717080b090c080a09]) (n := 100)
  decide +kernel

/-- 54 leaves below the indicated path. -/
theorem tilePos0655 : Checked
    (route true [13, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0b270f080a0f0f08270b170a090d2f170a0f0f080f0b090b0c170f0b0a270f080f0b0f0a090d170b,
    0x17080b0c0f0f0b0a0f0f080f0b0f0a0927170917090f0b171f0b370a1f170b0f0a091f0f08170f08,
    0x01170f090f0b0f0f09170a1f080f1709170a0f0f081f0b090d1f1f08]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos0685 : Checked
    (route true [9, 0, 1, 10, 4, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x082f0a27093f170b17090b170f0817090f17081f0b37090b0e1f270827090f1f08270b37090b0c0d,
    0x010f1708270a2f090f1708170b2f090b0f17081f0927170b27090b0c0f1f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos0799 : Checked
    (route true [1, 11, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01271f17080b172709372f090b0d370a]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos0919 : Checked
    (route true [2, 8, 10, 0, 11, 9, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01171709270a0f0f09270a0f0f092f0a0e1717093f0a1717092f0f080a0e0d0c]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos0978 : Checked
    (route true [2, 7, 1, 5, 7, 4, 3, 1, 9, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x2f0d0f080d090c0d090d172f0f08173717172f0d0f080d093f17172f0d0f080d090c0d090d0b1708,
    0x0117270f08170f0f0f0f0f0f090b090c0f0a0b371717]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1099 : Checked
    (route true [7, 11, 2, 1, 5, 0, 4, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4,
      3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos1236 : Checked
    (route true [4, 12, 9, 10, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080e27090d082f0f1f092709080b170f08170b090f1f0d0f0e170f090b0f080f0f0f0808270a0908,
    0x011f1f2f080817092f17090f0f082f0d08271709170f0b080c0f09170f080f090e2f1f0b2708170f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1347 : Checked
    (route true [12, 0, 1, 13, 11, 12, 8, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080f0e090f1f080b0a0e171f1f0c081717092717090f0f0e08171f0e0b090a1f273f0b1f0e090e0c,
    0x011f17170808170b17170f08081f0f0f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos1503 : Checked
    (route true [10, 2, 13, 4, 5, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b1f170f080b0e2f171f080b2f091f17080e0c1717081f0e1f092f171f080b2f0e0c0d081f2f0809,
    0x012f2f0b1f2f0827090c2f1f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1689 : Checked
    (route true [3, 1, 11, 0, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x17080837170f0e080a0f17080b2f091f1f0e081f27081f171708080a0f17080b2709270f09080d0c,
    0x011f171f0d0817091f0f0908170b372f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1802 : Checked
    (route true [9, 6, 5, 0, 10, 1, 11, 9, 6, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f0f1708270e1f2708370e0d0f1f08171f08370e0d0b09372f080c]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos1819 : Checked
    (route true [5, 6, 4, 8, 10, 0, 5, 4, 9, 1, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271f082f1f092f1f080b2f0d37080a]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1821 : Checked
    (route true [13, 4, 8, 10, 0, 5, 4, 9, 1, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127171f08371f090a2f1f0f080a0d0e170b]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos1965 : Checked
    (route true [3, 5, 4, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01172f081f09]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2008 : Checked
    (route true [11, 0, 8, 12, 10, 11, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0137170b1717172f08080d1f09272f1f09270b081f090a0d170b]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2513 : Checked
    (route true [10, 8, 0, 2, 13, 11, 7, 12, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f091f1f090a1727080e2f1f090c27171f0809270c270e0d]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos2529 : Checked
    (route true [13, 11, 0, 3, 5, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0a27080d0b171f08270a0f1f08270a27090b092f170e082f0f08270f08270e0b1f17080917080a,
    0x011f1708270a1f0f08270a172f090e0c3f270a0d27170a1f083f1f0a1f081f0f081f0a0e0c27]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2743 : Checked
    (route true [0, 5, 10, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08092f1f080e1f0c271f0927170a17091f0f0908271f090d0b1f0c091f2f091f1f0809370c1f080a,
    0x012f272f]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos3103 : Checked
    (route true [10, 5, 1, 11, 6, 2, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f2709171709081f0e270a]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos3419 : Checked
    (route true [4, 5, 9, 1, 7, 5, 9, 12, 10, 4, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5,
      5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f0b2f083f3f0b2f080c0d170a09370f0a080f173f3f0b2f083f3f0b2f080c0d170a090f3709080b,
    0x010f173f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3644 : Checked
    (route true [8, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f081f08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3768 : Checked
    (route true [12, 9, 12, 3, 4, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4137 : Checked
    (route true [8, 5, 9, 13, 11, 12, 7, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f090e273709271f1708090a270e0c27370a27270a0c1f0e082f37270e0c272727080a2f0e080b,
    0x013f2727080a]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos4762 : Checked
    (route true [3, 8, 6, 9, 4, 5, 3, 13, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f0f1f080a170b08371f0a2f370a2f0a171f082f0a370b171f08170b0a0c080d]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos4820 : Checked
    (route true [13, 2, 4, 5, 10, 13, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f3f0a2f2f1f27080a0e0b]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos5388 : Checked
    (route true [6, 5, 4, 3, 8, 0, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2717082f2f0d09170e082f17082f0a1f1f080b170e2f271f0a3f0b0d092f170837270b09170e080a,
    0x01171f1f0d0d271f080b170e1727270a0d3f0b09]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos6201 : Checked
    (route true [5, 9, 10, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f2f0909270c172709270c270a081f1f080d0b171f090a171f170a1f0c170d17080b270a0e092f0c,
    0x01270f2f091f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6218 : Checked
    (route true [8, 3, 0, 4, 9, 12, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0127271f0a092f27270a090e270c271f1f0a09271f1f0a090e2f0c0a1f271f0a09170c0d]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6349 : Checked
    (route true [12, 3, 7, 1, 9, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x270b270c0a2f2f27092f0b0f0b3f270b0d0a09082f1f2f1f27080b270c0a2727273f0b090a0e090c,
    0x012f2727370d0a270b091f1f]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos6586 : Checked
    (route true [10, 1, 7, 2, 11, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f272f09091727091f1f27080b09081f1f2708092f171f090b080a1f27270a091f172709090a0c0d,
    0x013f0f0f090b0f0f091717090b080f17080f0f090b0a271f2708093f171f0909083f1717090b0a0c]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos6604 : Checked
    (route true [0, 11, 9, 12, 1, 10, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0817172708090a0c371f1f0f08090a271737090a0c0e2f171f270a090a1f172f09270c0a0e0d090b,
    0x010f1f0a0f27091717082f0a1f1f0a0c17270a0d0a09171f2f080a0f1f092f171f0a090a1727]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos6647 : Checked
    (route true [6, 5, 4, 0, 3, 1, 2, 4, 6, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01273f0a]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos6944 : Checked
    (route true [1, 7, 2, 6, 4, 5, 3, 0, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f0f080a0f0f080b0f0f0a1f0b0e17170f0908170b1f0f0a17170a0b0a17170817270b0a0e0d0c0b,
    0x0b0f0f080a1f0f0a0e1727080f0f0817090b170f0f080b0a170f08170a0e0d0c17170f0a0a0f0f08,
    0x01171708170a170f0f08]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
