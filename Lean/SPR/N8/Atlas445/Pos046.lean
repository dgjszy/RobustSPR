import SPR.N8.Atlas445.Pos040

/-!
# Kernel checks of 839 closed cells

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

/-- 62 leaves below the indicated path. -/
theorem tilePos0182 : Checked
    (route true [2, 5, 1, 0, 11, 9, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos0446 : Checked
    (route true [2, 10, 1, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f0f0f0a080f0b0f17080f08090f0f08170f08090a172f0f0b080c0f17080d17080f0b17170808]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos0770 : Checked
    (route true [1, 12, 10, 7, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x090a0f0f0f0f0b0a0c170f170a0f0b0c091f0f080f0b170f080f0b090a0d0c0f0b0f080a170f0808,
    0x0f1709090a0f0b0c170f0a0f0f090f0f0f0b0a0f170a0f0b090c0f0f080f080f0b0f0f080f080f0b,
    0x011f1f17]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos0821 : Checked
    (route true [9, 7, 1, 6, 5, 7, 4, 9, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x171709091f080c2f270a1f1f171f1f0b0d09270c0d170f0f093f0d09270c0a1708091708370c0d0b,
    0x01271f080f0f09091f17080f17092f0d1f0c0f0809170c0d0f17091f0f17090a09170f09081f]) (n := 100)
  decide +kernel

/-- 83 leaves below the indicated path. -/
theorem tilePos1136 : Checked
    (route true [2, 5, 0, 4, 9, 1, 5, 0, 4, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0,
      5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1144 : Checked
    (route true [7, 11, 9, 1, 5, 0, 4, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4,
      3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 60 leaves below the indicated path. -/
theorem tilePos1200 : Checked
    (route true [2, 5, 0, 4, 9, 1, 5, 0, 4, 9, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0,
      5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d08090c,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f0f0f0f09090f0f0f09090a0d08090f0f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos1447 : Checked
    (route true [8, 11, 9, 13, 5, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127370b]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1482 : Checked
    (route true [13, 4, 12, 8, 3, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x170f08080e170b1f3f081f27170f08170e08091f2f081f1708270e17171708080b090a0e0d0c0809,
    0x010f1f081f17092f171727080e081f1f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos1916 : Checked
    (route true [1, 9, 10, 11, 5, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f080d270b3f27093f272f0d08171f08090a3f0b27171f08093f0b270e0e2f272708082f0b0d0c08,
    0x012f3f0e271f082f080d270b172f08270917]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2121 : Checked
    (route true [11, 5, 0, 2, 1, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01170f080f0e0f091f0a1f0f08170a0b0f08170f090f090e]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos2287 : Checked
    (route true [9, 10, 4, 5, 0, 8, 6, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127273709171f090e0f2708172f0809272f090e0d08272f17091f0b0809]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos2327 : Checked
    (route true [11, 8, 12, 0, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2708]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2791 : Checked
    (route true [5, 3, 6, 2, 11, 7, 5, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01373709270c1f2708091f2708372f090a370c2f3f0a0908]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos3045 : Checked
    (route true [8, 9, 4, 7, 12, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f27370a0a3f172f090a0c0e0d08270f0917270827093f1f090f2f0827092f3f27090a0d0c0e080b,
    0x01272f0f090a1f0f27080a170f0f080a0f17081717090a0c0e27272f17090e0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3436 : Checked
    (route true [2, 1, 7, 5, 9, 12, 10, 11, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5,
      9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos4148 : Checked
    (route true [8, 13, 9, 11, 12, 7, 10, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0e0c1f1708370a1f170a0c1f0e082717082717080a2f0e2f17082717080a170e0c27270a080d0b,
    0x01171f092717080a272f0a0d270e172f090827270b2727080a173f09171f090a]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4185 : Checked
    (route true [2, 4, 13, 5, 3, 1, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090b1f1f082f0a3f0b091f1709170a27270a2f17080c0e2f2f080d1f17081f0a0b37170a1f0b0908,
    0x012f2f0b3f0a2f2f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos4270 : Checked
    (route true [9, 5, 11, 5, 1, 3, 7, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f3f092f08]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4284 : Checked
    (route true [12, 8, 10, 7, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x270b09271727090a2f270a2f1f090b09080a1717270809171f270a09271f27081f270a0b09080a0c,
    0x011f2f1f27090809172f09171f09]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4519 : Checked
    (route true [7, 12, 3, 1, 6, 2, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a083f371f1f08270a080d0b37270a27170a0b090e2737272709090e0c1f1708170a2f0b27090a,
    0x012f2f081f0a2f0f0a0b171709370a2727092f1f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos4582 : Checked
    (route true [10, 8, 0, 9, 4, 7, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f270a090a2717082717080a0c0e2f2708272f090a1f1f0a0c1f2f091f1f1708090a172f090c0e0d,
    0x011f1f09270b1717092f0b0a171f09171f090a0c1f17082f2f08091f1708]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos4613 : Checked
    (route true [2, 4, 12, 10, 13, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f170b2f1f081f0a1f1f083708170a0b370f0a2f0b090e]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos4619 : Checked
    (route true [5, 8, 3, 6, 9, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f27082f081f1f1708092f0b272f09080c272f0908]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos5000 : Checked
    (route true [4, 9, 1, 7, 3, 4, 1, 9, 1, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08172f0d2f0b2f080c0d170a0937080d170a3f2f080d170f17370d170a2f08092f080d170a370d0b,
    0x01170f173f2f0b2f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5329 : Checked
    (route true [8, 7, 10, 4, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5465 : Checked
    (route true [0, 12, 4, 10, 8, 6, 2, 5, 4, 3, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x081f170a0f0f0a082f17080d0c0b1f1708271f080b2717080d091f170a170f081f0a0b2f1f0a090a,
    0x012f2f0a2f1f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos6138 : Checked
    (route true [3, 11, 12, 3, 8]) := by
  apply checked (s := stream [
    0x01172f08]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos6293 : Checked
    (route true [10, 1, 9, 11, 6, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01172f170809272f1f370a092f08270e090a1f0f3f090a0c17370a0d3708170e]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos6378 : Checked
    (route true [9, 13, 4, 12, 7, 3, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x272f080b170f08270a1f17080e2f0b092f2f0a2f1f17081f0c0d0b3f270a2f0e2717091f0b0b0908,
    0x0127270a270e]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos6427 : Checked
    (route true [12, 0, 9, 11, 6, 5, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f170a273f0b171f090a0c0f2709170f080a2f3f1f0a090c0e371f1f08082f2f370a0c2f0b0e0b]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos6489 : Checked
    (route true [8, 11, 6, 5, 3, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01271f081f0e1f0b2f2f17082f0b270e0a0d]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6493 : Checked
    (route true [11, 6, 12, 3, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f1f0e170b0d2f171f080e2f0f0b2f1f170b0a0e170f0f080a271f1f17080a090e080d173f080b09,
    0x011f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos6508 : Checked
    (route true [9, 11, 6, 12, 10, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01172f0a0f0f081f082717080e272f17080a172f0a0e0d171f0e271f0b080b09]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos6620 : Checked
    (route true [5, 10, 1, 9, 4, 6, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f172f17080a17080c]) (n := 100)
  decide +kernel

/-- 49 leaves below the indicated path. -/
theorem tilePos6883 : Checked
    (route true [3, 1, 7, 2, 11, 6, 12, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x1f17080a0e270f0f08090f0f080b0f0f080f0f08090f0f080f0f0809080a170f081f1f090a0e0c0d,
    0x0f0f0f08090f0f080f0f08090a0f0f080f0f080a0e0c0f0f09170b17270b0f0f081f09080a0f0f08,
    0x010f0f090f0f080f0f08090a170f0f080a0e]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos6897 : Checked
    (route true [4, 6, 9, 5, 10, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x010f1f0a172f0a27273f0a0b2f080a09]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
