import SPR.N8.Atlas445.Pos176

/-!
# Kernel checks of 765 closed cells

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
theorem tilePos0252 : Checked
    (route true [12, 0, 1, 9, 4, 5, 0, 1, 5, 0, 1, 1, 0, 5, 1, 2, 11, 3, 1, 0, 5, 4, 3, 2, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos0320 : Checked
    (route true [5, 7, 11, 2, 1, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x272f2f1f2f080c082f0927271717080c0827090a081f091f1f1708082709272f1708082f090a0e0b,
    0x013727171f080b0f1708170e370a17090c081f091f1f0827081f090e]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos0534 : Checked
    (route true [13, 5, 4, 3, 2, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f0f081f1f0f080b27171717080f080b0e0d0c0f0f0809170a3f0b1708]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos0581 : Checked
    (route true [4, 13, 3, 5, 9, 8, 10, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f0c2f1f080e0d1f1708170e271f081f0e0d0a0f1f0f080b0f0a170e0f0f17090b170a1f0e0d0809,
    0x012f2f1f08270a0927172f0b092f0e1f0c0d1f1f080f0f082709170f080e0b0f0f08271f0e0b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0814 : Checked
    (route true [0, 12, 7, 2, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos0865 : Checked
    (route true [2, 1, 10, 0, 11, 9, 7, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012f1f091f17091f0a0c]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos0943 : Checked
    (route true [4, 9, 8, 7, 12, 10, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01171f093f2f092727080a3f1f0a171709270a090d0b1f1f091f1f091f1f090a2727093f0a090b08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0973 : Checked
    (route true [11, 3, 7, 1, 2, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos0996 : Checked
    (route true [9, 1, 7, 4, 5, 3, 7, 8, 9, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x2f080e2f083f1f37092f0827081f1f09270827080b1f1f1708091f082717081f081f080b0a0d0c0b,
    0x012f1f082708271f081f081f271f080927080b2f172f090e0a0c2f37270b]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1573 : Checked
    (route true [6, 2, 4, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012717082f1f081f2f083f0c170f081f0c270d080b09170e]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1805 : Checked
    (route true [9, 6, 12, 0, 10, 1, 11, 9, 6, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f37272f083f0b0a08271f270b080c09]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos1909 : Checked
    (route true [3, 9, 13, 4, 12, 0, 8, 2, 10, 11, 5, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f2708270e08272f3f0c0809]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1957 : Checked
    (route true [4, 0, 8, 9, 10, 11, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f172708090e172f270c08271f270808370e0d27271f09372709270e370b0d08091f171f08090e0d,
    0x011f0f172f081f0e0d1f17090908]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos2081 : Checked
    (route true [4, 8, 5, 0, 2, 10, 13, 11, 5, 7, 9, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0908171727082709080b2f2f0f09080f2f080f0f080f0e2709080b0a0f170827091717081f090a0e,
    0x011f171f081f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos2173 : Checked
    (route true [4, 12, 0, 2, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b1f270f08170a090f0f091f1f0f08090b17080d0e0f1717090e0a0b0f170f080f080b170a0f0909,
    0x012f2f170809171f091f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2187 : Checked
    (route true [4, 12, 7, 2, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x082709172708172f083709080d0e080f1f081f1727082f090e080a0b0f0f081f0a0f1708170a0b09,
    0x010f17080f17081f090817172708080a270f1f08170b0f17]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos2244 : Checked
    (route true [9, 4, 8, 10, 11, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x170f08081f170917170817170f170b0a09171f08170f082f0f1708270b090e0a0d0c080d0e270b09,
    0x01171f081f17]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos2450 : Checked
    (route true [0, 9, 4, 6, 12, 3, 8, 2, 11, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f09372f090a270d]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos2510 : Checked
    (route true [6, 11, 7, 12, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f17170809172f08171f0809370e0a]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos3007 : Checked
    (route true [5, 9, 8, 4, 0, 12, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b3f270e27272708081727081f1708272f0a0e082f272f0a080d0a091f2f1f1f08270b08090b0c0e,
    0x012f1f1708170b27371f2f0a0809171f080b0c0e2f2f172f080a09171f08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3205 : Checked
    (route true [13, 3, 5, 5, 9, 1, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3952 : Checked
    (route true [2, 1, 9, 0, 1, 6, 5, 11, 10, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4010 : Checked
    (route true [3, 11, 9, 1, 7, 3, 11, 1, 9, 7, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f082f080b0f3f092f082f080f3f170a092f082f080b0c0d170a093f080d170a3f2f08270d2f080d,
    0x01170f170f3f092f082f080f3f170a09]) (n := 100)
  decide +kernel

/-- 59 leaves below the indicated path. -/
theorem tilePos4077 : Checked
    (route true [7, 10, 12, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17170817090b171f0817090f0f0a17090b1f0f081709170f0a17090b080a271f09170f090a090e0c,
    0x080a170917170a0f0917090a080e0f0f0f090a1f0f090b1f0f091709170f0a17090b0a17170f090a,
    0x010f0f0a27270a0a0f0f090f0f0f080a0a0b270f0917170a0a1f0f170a0a0b1f1f0a090f170f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4189 : Checked
    (route true [4, 6, 5, 10, 1, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09171f090a3f2f09372f090a0b172f090809171f09270a0f081f2f091f27093f0a0b1f0809270e0a,
    0x011f170a172709370a2f080f1f090c0b170e17081f1f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos4281 : Checked
    (route true [9, 11, 5, 1, 10, 7, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01172f3709171f09080a]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4365 : Checked
    (route true [5, 4, 0, 8, 3, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f2f08091f0e0827171f090a1f370a083f0e0d092f27082f27092f1f2708091f0e08090b271f080e,
    0x01271f082f0837370927]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4696 : Checked
    (route true [12, 10, 13, 9, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a090e27370a17170a3f272f0a080b0f1f08270a0f0f09171f081f09080b091f171f09090c0e0a,
    0x01270f2f09273727]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos4723 : Checked
    (route true [12, 10, 8, 9, 11, 0, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0f0a172f081f09171f0b0a0c27270a0f1f080a2f171f080b172708091f2f080f1708090a0c0e08,
    0x010f0f08170a1f0f0a27170b172f080a0c0e]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos5757 : Checked
    (route true [2, 12, 8, 0, 10, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09372f093f0a0f1708170a090b08271f090f17092f0a0f0f09270a090b172f1708271708090b080c,
    0x012717081709170f090a0f0f08170a2f0f092717090c0d2f170a0a0f0f081f0a090b271f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos6071 : Checked
    (route true [4, 5, 0, 10, 1, 2, 4, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x011f1708171708371f1708080b09271727090b37080a1f1f0f082f0d090e]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos6133 : Checked
    (route true [7, 2, 11, 5, 10, 7, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x011f2f091f2f0a091f0b]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6198 : Checked
    (route true [5, 10, 9, 7, 11, 13, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0b1f1f090a171f091f270827090b272f0b0a08172f09171f090a0f1f091f37090b2f3f090a080c09,
    0x011f172f08270a370c0927171709]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos6385 : Checked
    (route true [4, 7, 12, 10, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f1f27090b09171f092f272708090b081717092f1f1708090b3f1f2f090b080a2f17081f0f080a0e,
    0x011f2f1f080b]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6510 : Checked
    (route true [11, 13, 12, 10, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x08270b090f0f0a171f091f17080b1717082717080b0f0f0a0f0f0a0b090d170f0a0f0f0a0b080e0a,
    0x01270f0f08170f08]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos6910 : Checked
    (route true [7, 2, 4, 5, 1, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x01272f081f1f080a273f0a270b0b1f1f091717090a2f1f0a270b1727081717080a370b0d0b09]) (n := 100)
  decide +kernel

/-- 54 leaves below the indicated path. -/
theorem tilePos6928 : Checked
    (route true [1, 0, 2, 11, 12, 1, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x080f0f090a0e0c170f0a1f0b0f0f08170a3f0b0e0f0f090f17090a1717090f0f0837090a0e0c0d0b,
    0x0f0f080a0e0f0f090f0f090a0f0f09170f080a0e0c0d170f0f090a171f09170b0e0f1709170b0f0f,
    0x010f0f090f0f080a1f0f0a0f0f08170a0e0c0f0f090f0f080a0f0f09]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
