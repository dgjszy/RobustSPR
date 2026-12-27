import SPR.N8.Atlas445.Pos185

/-!
# Kernel checks of 716 closed cells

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
theorem tilePos0114 : Checked
    (route true [8, 0, 9, 4, 5, 0, 1, 9, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 59 leaves below the indicated path. -/
theorem tilePos0244 : Checked
    (route true [2, 11, 5, 0, 1, 2, 4, 5, 0, 1, 5, 0, 1, 1, 0, 5, 1, 2, 11, 3, 1, 0, 5, 4, 3,
      2, 1]) := by
  apply checked (s := stream [
    0x0f0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0c0d0908,
    0x0f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0f0f0f0f0f09090f0f0f09090a0f0f0f09090f,
    0x010f0f0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080f0f0f0f0f0909]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos0502 : Checked
    (route true [2, 4, 12, 0, 8, 10, 11, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x08091717080a271f0b2f0b2f0a0b3f17082f09270e271f0b1f1727080b2f0a082f272f0808090b0e,
    0x013f171f080b170f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1117 : Checked
    (route true [7, 2, 5, 0, 1, 11, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3,
      9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos1249 : Checked
    (route true [4, 13, 12, 7, 2, 1, 10, 4, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f082f171f08092727090a0b270c]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1308 : Checked
    (route true [11, 8, 10, 11, 13, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01272f2f1f09170b0a0e37081f0d271708170a1f09270d27080a270b]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos1426 : Checked
    (route true [4, 7, 12, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171f082f3f091f0e082f27270908092f2737090817271f0908090b27171708090e]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos1612 : Checked
    (route true [4, 12, 0, 3, 13, 2, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x170f08080b0e2f170a0f2708090f0f09082717170f0808090b2f0f0e0f083f170e0f0f08080b0e0a,
    0x012f0f2f08170f08170f0e0c1f17081f0f0e0c0d08090f1f080b37272f0c170f0e080927]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos1682 : Checked
    (route true [1, 0, 5, 6, 10, 9, 11, 7, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f27082f0b]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos1882 : Checked
    (route true [13, 5, 10, 7, 4, 5, 9, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f08]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos1937 : Checked
    (route true [0, 1, 2, 10, 11, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a2717090b0e1f2f170b081f09271f2f080817090a3f0b2f1f092717090a270e3f1f090b0e0d0c,
    0x012f171f080a2709270b2f270f1f080a080f1f08092f0b2717092717]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos1985 : Checked
    (route true [9, 10, 11, 12, 0, 8, 2, 6, 10, 12, 4, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f171f080e1f0b082f27093f1f0a1f0b171708270a270b171f080c0e080d2f2f1f092f0b0809]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos2178 : Checked
    (route true [1, 4, 5, 7, 2, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f2f082f0a370f09170a0b]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos2436 : Checked
    (route true [9, 7, 12, 3, 1, 2, 4, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x081f0a271f082f0a0e37270a3f370a0e08271f0927080d0b271f0a272708082717080d092f2f090c,
    0x01271f0a271f08081f1f0827080e2717080d1f1f]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2523 : Checked
    (route true [2, 13, 4, 0, 3, 5, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f081f0a170e270f0a170e2f082717081f0e0d0b1717081f1f080b2f09092f08]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos2531 : Checked
    (route true [2, 13, 4, 7, 3, 5, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e1f27081f0a1f0f080e371f09270a1f0e0c272f081f0e1f1f081f0a170e0c0d0b1f270b2f0a0908,
    0x0137170a1f0e171f08170a171708170a270e0c1f2708270a0d0b2f1f0a092727082f0a27]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3086 : Checked
    (route true [8, 9, 4, 6, 12, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f270b270e0a]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos3126 : Checked
    (route true [2, 4, 0, 12, 3, 1, 11, 6, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f1f08270a0b272f083f1709370a0b0927372f09170a0b0817270f08090e]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3389 : Checked
    (route true [0, 1, 4, 10, 5, 9, 12, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1,
      6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f3f0b]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos3541 : Checked
    (route true [5, 3, 11, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f3f2f0d2f081717090a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos3607 : Checked
    (route true [8, 6, 4, 7, 10, 2, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f09270827083f2f092f0827080a]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4095 : Checked
    (route true [5, 0, 3, 1, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f17081f091f17080a1f1f092f0a0e2f27092709271709082f1f080d271f081f090a371f0a0e0c]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos4585 : Checked
    (route true [0, 9, 11, 7, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x271f080a0c27370a2f1f081f170827090a0c0e0d2727272f080a0d0b2727082727080a1f270a0b09,
    0x01272f0a270b2f1f27080a1f27082f091f27082f0b0a0c0e171f0a37]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4662 : Checked
    (route true [7, 12, 3, 8, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a2f0b09081f270b1f170a09271f093f1f0a0b1717091f17090b09080a2f171709092f3f090a0c,
    0x013f3f093f0b1727082f0a1f1f090b27]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4962 : Checked
    (route true [12, 7, 9, 5, 1, 6, 7, 5, 4, 3, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4966 : Checked
    (route true [4, 5, 9, 8, 6, 7, 5, 4, 3, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x082f1f080937080a2717082f0a082f3f1f0837270b27080a0e2f3f0a2f08092f2709082f1708080b,
    0x012f2717080b371f08093f082f2f0827]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos5194 : Checked
    (route true [10, 9, 1, 7, 11, 10, 9, 1, 7, 3, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f09170a090c0f37170a090f3f170a1f08090c0b0d0f08170a090d0f08170a3f2f082f0d2f080d0c,
    0x01170f1f0f1f2f09090f080c170a090d0f08170a3f2f082f0d2f080d170f170f2f170a090f0f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5442 : Checked
    (route true [7, 8, 3, 4, 9, 12, 0, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a0f0f08090a1f2f17080a0e2f3709271f17090a17270a0827170f080a090a1f0f1f090a0e0d0c,
    0x011f2f1717080a0a170f0817090f0f080f0f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos5536 : Checked
    (route true [10, 8, 9, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f170a2f08091f270a272f082f2708082f2f091f1f1f0809080a090d]) (n := 100)
  decide +kernel

/-- 49 leaves below the indicated path. -/
theorem tilePos5767 : Checked
    (route true [3, 0, 11, 9, 5, 8, 7, 10, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172708091f1f091f27080f0f0909080a1727091f0f081f0f08090a0e0c0d0f270a0f0f0a0f090a09,
    0x09271f090a1717091f17090a0e0c0f17081709170f0a0f0f08090a1717091717090f0f08090a0e1f,
    0x010f0f080f170a0a170f08170f090a0e0f17]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos5885 : Checked
    (route true [7, 9, 4, 12, 10, 7, 1, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x0127273709082f0d270b1f0b]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6050 : Checked
    (route true [1, 0, 9, 4, 5, 10, 7, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0b2f1f0b0a271f081f0f080a0c0e2f170a2f0b3f1f0b3f1f0b0a271f082f17080a0c0e0d371f0b0b,
    0x012f1f0b2f0a371f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos6192 : Checked
    (route true [5, 10, 9, 0, 11, 13, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f0a171f093f2f090b2f27090a171f0b1f0a083f1f2f27080b09272f17080b0a1727091f0a080c0e,
    0x012f270b2f08]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos6314 : Checked
    (route true [5, 10, 0, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0127370a2f0837171f090a2f0d2f080f2f090c0e]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6338 : Checked
    (route true [2, 11, 12, 1, 10, 7, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f1f27082f0a0937270a1f1f092f0a1f17081f0a271f0a0c0e091f2f08371f0a372f0a0e090d0b08,
    0x010f0f1f09092f171f09370a090b]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos6920 : Checked
    (route true [8, 7, 2, 11, 5, 1, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x171f0809171f090a0c0d170f17090a170f0f080a170b0c1f0f1f080a170b3f0f17090a270b0c0d0b,
    0x010f1f090f17080a0f17090f0f090a0c2f171f0809171f090a1f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
