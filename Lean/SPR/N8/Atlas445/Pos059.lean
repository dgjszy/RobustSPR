import SPR.N8.Atlas445.Pos053

/-!
# Kernel checks of 738 closed cells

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
theorem tilePos0224 : Checked
    (route true [8, 2, 5, 1, 11, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0567 : Checked
    (route true [4, 13, 12, 9, 8, 3, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x27270927171f080f0e0908271f1f09080f27080b2f0f081f0f0e0b270f1f0b0917170a0e0d080a09,
    0x01272f08]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos0735 : Checked
    (route true [12, 4, 9, 10, 13, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f080f17080b1f270b090c0d0817171708080a17370f27082f090c3f0a080b17172708082f0b090e,
    0x370f09270b0f0f0b0f0f080a0f2f08091f1f080f1708090c0f0f080f0f080b170f0b0a1f170b090f,
    0x010f17080f0b]) (n := 100)
  decide +kernel

/-- 51 leaves below the indicated path. -/
theorem tilePos0764 : Checked
    (route true [1, 5, 10, 7, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f081f0f0b0f080c1f0f080f0f080f0b0c090f0f080f0b0f0f08090a170f080d0c0f0b0f080f080a,
    0x080d1f2f0f0b0f080a1727080f17080a170f0b0f0b1708092f080d0f0b17170b1f0d080c0f0f0b17,
    0x01270f08171717080f0f0f080c0f0b090d0f0b1f0817]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos0905 : Checked
    (route true [10, 9, 11, 2, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f1f170a0b272f090d2f27090827270c2f1f1f08270a0b0d170809]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1185 : Checked
    (route true [8, 11, 2, 1, 5, 0, 4, 2, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5, 4,
      3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos1276 : Checked
    (route true [0, 3, 2, 13, 4, 12, 8, 10, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x17081f0a270b1f1f2f0b170e090e2737370b09271f17080b0a3f0e0c271708270e2f1f0a170e0c0d,
    0x0127]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos1729 : Checked
    (route true [9, 4, 6, 5, 10, 8, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271f08272f09270e1f1f0a2f0d1f0e081f2709170c270e2f0f081f0d170c1f0e080b09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos2370 : Checked
    (route true [2, 1, 0, 1, 0, 11, 3, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos2389 : Checked
    (route true [1, 11, 7, 10, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a090c171f090f0f0f09090f0a090f0f0f0f0909092f0a0c081f2f0f1f0908090b0d170f081f0d0a,
    0x1f0a17091f0f2f0f0a1f0b0f0a090f0a090f0f090f2f0f0a0f0f0f09090c0f0f09081f0b0f0a090f,
    0x0127]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos2587 : Checked
    (route true [6, 9, 4, 3, 12, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127272f09271f0a081f0e09]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2600 : Checked
    (route true [4, 10, 12, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137270a3f1f2708270a0b0937271f082f0a0b082f17080e2f170827171708270a0b092f0e0a]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2906 : Checked
    (route true [2, 4, 7, 5, 10, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012717170808370a3f271717080e08171f080a0b2f2f0b09]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2976 : Checked
    (route true [2, 4, 13, 5, 10, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f091f0a27171f090f0a0e0b2717081f17080b1f0a09]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos3107 : Checked
    (route true [8, 4, 13, 2, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09273f170a090e272f17082f0a2f080e270c0d27371f0a090e0b2f0f082f17170909371f0a0e0b0a,
    0x011727091717]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos3184 : Checked
    (route true [2, 7, 8, 6, 4, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x092f272f0909081f0c0d1f2f0a2f0b171f09172f0b270a09171f09270a2727093f0a09082f0c0d0b,
    0x01271f090f0f09091f171709]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3232 : Checked
    (route true [12, 7, 5, 11, 5, 10, 9, 8, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos3256 : Checked
    (route true [2, 13, 11, 7, 5, 10, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f090f0f0a0f090b1f1f081f09271f0a1f092717092f17082f0a271f09090e0c0b0d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3497 : Checked
    (route true [12, 9, 1, 7, 5, 9, 12, 3, 11, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5,
      9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3720 : Checked
    (route true [7, 5, 9, 12, 10, 11, 9, 1, 7, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080d170a093f080b0f173f3f0c2f080d170a093f080f173f3f0c2f080d170a093f080b0c0d170a09,
    0x010f170f173f3f0c2f080d170a093f080f173f3f0c2f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos3755 : Checked
    (route true [3, 11, 9, 1, 7, 10, 11, 1, 9, 1, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0d092f080b0f3f2f08170a0937080f172f0d0937080b0c0d170a093f080d170a173f2f08090d,
    0x01170f170f3f2f08170a0937080f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos3921 : Checked
    (route true [0, 1, 3, 1, 9, 6, 11, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012737082f0d270a1f0a]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4061 : Checked
    (route true [3, 4, 9, 1, 7, 11, 1, 10, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x0f172f0d092f080f173f0d170a092f080b0c0d2f08170a170a2f0d090f1737081f0d170a091f0a08,
    0x010f170f172f0d0927080f173f0d170a092f080b]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos4098 : Checked
    (route true [4, 5, 7, 3, 1, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x082f082f1f08090d271708170a2f0d27082717080b1f1708090a27171f091708091737090a1f0e0e,
    0x0127270a2f1f17080a270e0c1f1f0a082f3f080b271f082f08370b09272f]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos4317 : Checked
    (route true [6, 4, 5, 0, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f091f27090a]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4426 : Checked
    (route true [12, 1, 10, 0, 9, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080f090a0f17080f090f0f080f0f080a0f0f08090a170f080f090f0f080f0f080a0f0f08090a0e0c,
    0x0127171f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos4654 : Checked
    (route true [4, 0, 12, 3, 8, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137271f080b1f1f0837171f09080b1f0c09271f082f0817170827171708080b170c090a]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos4930 : Checked
    (route true [10, 8, 9, 6, 4, 12, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a272717080a0e37170b2708272717080b170e17170a1f270a0b092f2717080a080a171f0a0e0d0c,
    0x1708090a2f17080e27171f08270b09270f0f080a1f270a0f1708170f0a0b090c270f0817170a0b08,
    0x01271f1f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5155 : Checked
    (route true [11, 10, 9, 1, 7, 4, 3, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080f0f0f09170a090f173f0d1f08170a090c37080b0d170a093f080d170a173f2f082f0d2f08090d,
    0x01170f170f173f0d2708170a090f173f0d2708170a090c37]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos6027 : Checked
    (route true [2, 4, 5, 10, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x01273f0b271708272f08271708080b09]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos6287 : Checked
    (route true [2, 13, 11, 12, 7, 3, 1, 2, 11, 6, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x090c0d2f0e2f170b2f1f0b2f0e0d0b091f27270a0b372f0a1f27081f0b1f1f08270a0d270e0b0908,
    0x012f270a37270b1f0e0b2f170a2f2f0b0c2f1f0b1727]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6358 : Checked
    (route true [9, 4, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x080a0d171f0a081f0f080e372f1f1f082f080a090f270927080d370c270e2f3f0b170e270d080b09,
    0x013f172f091f3f170809270c0a171f0f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos6464 : Checked
    (route true [0, 2, 11, 1, 5, 3, 7, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x17081f0a37270a0c0e0f1f080f0a1f0f0a2727081f0a0c0e090d2f2f2f090e270b273f2f0a0e090b,
    0x010f1f08170a2727080f0f080a0e1f0f09270a092f170a2f1f0a0c1f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6781 : Checked
    (route true [10, 9, 7, 11, 13, 5, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f090f17080a0c091f271f0a09270f0a0f0f090f0f080a080f0f09370a0f17090f0f090a080c090d,
    0x010f0f082f0a0f0f08270a0f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6852 : Checked
    (route true [0, 10, 1, 9, 11, 6, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x27370a170f0a08090a17270a0e0d17170b0f170f0809170e0a2f270b171f2f09092f08270e0a0d0c,
    0x01170f080f170f08090a2f0f080e170f082f0b27]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos6921 : Checked
    (route true [3, 0, 9, 11, 5, 1, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x013f2f1727080909]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
