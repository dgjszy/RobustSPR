import SPR.N8.Atlas445.Pos146

/-!
# Kernel checks of 794 closed cells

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
theorem tilePos0281 : Checked
    (route true [8, 5, 9, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos0409 : Checked
    (route true [11, 2, 8, 3, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012717082727081f080e172f080b2727082f1f1f082f0b090e0d]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos0841 : Checked
    (route true [10, 7, 9, 8, 5, 7, 11, 9, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x08092f080b1f171f0909172f092f081f080b0a1f2f09172f091f0a091f2709270a3f270a09080c0d,
    0x010f0f0a0f0f090f0f090a0f0f0a0f0f0909080c17270927081f083f2708371f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos0898 : Checked
    (route true [2, 6, 4, 2, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0137272f0909]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0994 : Checked
    (route true [10, 8, 9, 0, 4, 5, 3, 7, 8, 9, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0f170b0f17080a270f091f0a0e271f081f17081f090b1f17090a2f2f1708092f17080a270e0e0d0c,
    0x01273f0b]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos1838 : Checked
    (route true [0, 10, 2, 5, 6, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f0f08270b0d270a2717083f171f081f0a09272f09372f0b090b1f2f092737090b0d0e2f270b0a0c,
    0x01271708270b3f08]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos1899 : Checked
    (route true [7, 8, 2, 10, 4, 5, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f08090d370b271f08271f0809172f080b0a2727080c2727080e2f27082f27080a370b270c270e0d,
    0x012f1f270908371f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos2075 : Checked
    (route true [3, 13, 11, 12, 0, 9, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x08170e090f0f08170b17081f170b0e17170f08090f08170e0c0d27170f080f0e082709170f090809,
    0x01271f170917]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos2362 : Checked
    (route true [7, 10, 2, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17090d0c1717081f09170f080a270f093f081f17080a0b370d2f1f0f092f08370a270d0b0c0d1709,
    0x0f080a0b2f17081f2708170f080f0e081f091f0f080a0b0d2717080f0a2f08172f170f08082f0a0b,
    0x011f1f17080f0f08080f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2555 : Checked
    (route true [6, 4, 3, 7, 12, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f092f1f1f08270a0b08270e2f2f08092f170f08081f090a]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2690 : Checked
    (route true [0, 10, 1, 13, 4, 12, 3, 8, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f08172f1f0a090a17270a0e272f1f1f080a092f0e0c2f1f1f082f2f0a0a092f0e27271f080a0c0d,
    0x011f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos3091 : Checked
    (route true [8, 4, 13, 12, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f27092717080b0a1f170a1f17082f0a0e1f0f0f080a170f08170f080a2f373f0a090c0e0b0a]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos3105 : Checked
    (route true [8, 11, 6, 2, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f2f37170a092f17082f0a0c272f1f082f0a090d2f0e0b1f271708270a0b0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3233 : Checked
    (route true [12, 11, 5, 10, 9, 8, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3535 : Checked
    (route true [2, 1, 7, 5, 9, 12, 10, 4, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9,
      1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3684 : Checked
    (route true [8, 7, 5, 9, 12, 10, 11, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3866 : Checked
    (route true [7, 10, 9, 1, 9, 1, 5, 11, 10, 0, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f08090f0f0f09090c2f0d0f0f091f0d080f0f0f09090f0f0f09090c0f0f0908270d0b0f0a090c,
    0x010f0f0f090f0f09082f0d0f0f090f0f09081f0d0b0f0a090f0f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos4171 : Checked
    (route true [8, 0, 2, 4, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x370b08270c091f0c0a1f172709092f08270c1f1f17080927081f0c0a0e2f172708270a09170c0d0b,
    0x011f172f0909173f090a0f27090d1f0c172f08271f0a1f2f090b09270c1f1f09171f092f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos4268 : Checked
    (route true [9, 4, 5, 1, 3, 7, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f1708271f0827081f0b2f08090d]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos4422 : Checked
    (route true [8, 5, 10, 7, 2, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a2f270a371f0a09371f27090b1f17091f2f080a09081f27091f1f0909271f0a2f170a09080a0c,
    0x1717090b1f1f0b091f17091f170a0b170f091f0f090b09080f0f09170f090b17171f080b170f0a09,
    0x0127]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos4479 : Checked
    (route true [2, 3, 8, 11, 0, 2, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08170a090d271f0a271f0a090c0d2717080e1717081f0a1f27090c2f1f08370a1737090c0d270e08,
    0x01170f090f0f080a272709271f09090c2f170a0f0f0a09170f081f0a0f0f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4703 : Checked
    (route true [12, 3, 8, 2, 4, 0, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f0a0c0e1f170b171f08171f080b0c270a1f2f0b0f2708092717090a2f171f0809272f080a0c0e08,
    0x01170f0b0f0a1f0f091f0a1f1709]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos4980 : Checked
    (route true [0, 5, 4, 10, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f270a2f0937271f0f080b0c0a370f0a09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5222 : Checked
    (route true [8, 7, 11, 10, 9, 1, 7, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5239 : Checked
    (route true [2, 10, 1, 9, 0, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 53 leaves below the indicated path. -/
theorem tilePos5551 : Checked
    (route true [11, 5, 3, 8, 2, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090e0f0f0a170f081f0a0b0f17080f0f0a0b091f0f080f0f08170a0b0817170a1f2717080b090e0a,
    0x0f0f080a0b092f0f080f0f080a0f0f0817080f1f090a0b081f1f0a1f2f0f090b2f0f0f081f0a0b08,
    0x01170f0e0f0f080a0f0f080f0f083f0e0c0b0f0f080f0a0f0f08]) (n := 100)
  decide +kernel

/-- 61 leaves below the indicated path. -/
theorem tilePos5564 : Checked
    (route true [13, 4, 5, 7, 3, 1, 9, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f1f0817090e0c1f0f1f080e1709171f0f170b0a081f092f0f2f080a2f090e0c0b0d170f0909080a,
    0x0e0c170f0f090e170f09170b0f17080f090e0c0b170f17080f0e081f090f0f080f0f080a0f170809,
    0x0f17080f091f17090f0f090e0c080f1f08091f0f09170b0f090f0f080f0f080a0f0f080f090f2708,
    0x0117]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos5700 : Checked
    (route true [11, 5, 3, 0, 8, 2, 4, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f2708172708090e1f2708171709171708270a080b171f08271f1709080b091f2708171f08090e0a,
    0x011717081f1f09081727081f270a1717080e080b2717270808270f1f081f09080b09]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos5730 : Checked
    (route true [10, 0, 8, 2, 11, 12, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f090f0f080a0f0f09170f080a0c170f083709170f090a0f0f080f0f08091717090a0c0d]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos5857 : Checked
    (route true [3, 8, 7, 6, 7, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0f0f080a370f0b0b0f170f090a091f0f0a0f17080a170f0f0a0a0b0f0f08270f090a09080a0d0c,
    0x370b0f0f0a090f0f0a0f0f0a0b0f0f0a09080a170f0f0f080a0f0f0f080a080c0f0f0809170b0f0f,
    0x010f1f0f090a0f0f080f0b1f090f0f0a]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos5917 : Checked
    (route true [5, 0, 3, 1, 2, 4, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01372737270e0837372f0c080a2f0b092f17080e2f1f08170e0c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos6063 : Checked
    (route true [3, 8, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos6068 : Checked
    (route true [5, 0, 3, 1, 2, 4, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x2f3f0e370b0809170b2f1f27082f1f08082f0b090e0a1f3f271f080809270b371f272f08090a0e0c,
    0x011f272f0c0827272709]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos6372 : Checked
    (route true [6, 11, 5, 7, 3, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f27170809272f1708090a1f0e]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6634 : Checked
    (route true [2, 4, 1, 3, 12, 7, 2, 4, 13, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x371f0b1f2708271f08270a0c0e272708271f082f0a0c0d3f270a0937271f0b2f0a272f08090e0b08,
    0x012f370b2f1f09092f170b0b]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6725 : Checked
    (route true [12, 7, 2, 4, 5, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0b0927270b170f090a171727090927173f0b09082727170a090a0c371f1f091f1f090a1f0b0c0b09,
    0x011f271f0a2f270c]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos6915 : Checked
    (route true [12, 10, 1, 0, 2, 11, 5, 1, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x08090f0f090a0f0f082f090f0f090a0e0f17080f0f08090f0f090a0f0f080f0f08091717090a0e0c,
    0x010f0f080f0f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
