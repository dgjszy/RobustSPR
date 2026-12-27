import SPR.N8.Atlas445.Pos007

/-!
# Kernel checks of 781 closed cells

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
theorem tilePos0218 : Checked
    (route true [8, 0, 9, 4, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos0271 : Checked
    (route true [9, 4, 5, 0, 1, 5, 0, 1, 1, 0, 1, 5, 9, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f0909080f0f0f0f0f090f0f090f0f0f0f090f0f090f0f0f09090a0c0d080a0c0d09080a0c0d0809,
    0x010f0f0f0f0f0f0f0909080f0f0f0f0909080a0f0f0f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos0392 : Checked
    (route true [0, 10, 5, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x08170e2727091f0a172f0b17081f17080d1f1f090a0c17170809171f0d1f090e0b0c2708270d1f0a,
    0x0137170f081f0e17090b2f17]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos0425 : Checked
    (route true [0, 10, 13, 9, 4, 5, 8, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012727091f0e1f2709170e0c1f1f17080b270e0d1f1f17080b0a]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0696 : Checked
    (route true [10, 11, 12, 9, 0, 8, 10, 4, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f270808170f0917171f080b080d171f08272708080a171f0f09081f2f0b0a092f27081f1f08090e,
    0x010f1708]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0830 : Checked
    (route true [0, 2, 7, 1, 5, 7, 11, 9, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos0859 : Checked
    (route true [2, 3, 0, 11, 9, 7, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1f17082f0b370a2f1f270b090e0c270f082f0b2f1f080c0d1f0f08170a271f0b1f0a0c3717080d09,
    0x0137270b1f0a1f27092f0a0e]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos0914 : Checked
    (route true [2, 3, 0, 11, 9, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x080b1f170b0a1f27092708170f082f0b0a0e0d0c1f170a170f091f0f080a1f170b1f0f090a0d0c09,
    0x0a0e1f170b1f0f080a1f1709270f080a0e0d170f08370b1f0f0b0a27370b3f270b0a0e271f081717,
    0x01170f090f0f080a0f0f080f0f08]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos1237 : Checked
    (route true [11, 12, 9, 10, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x372708170f080e1f090d0c080f171708082f090b170f08091f1f0e0f0e1f0b0f0f0f0808270a0908,
    0x012717092f0f0f081f0d0817092f0f0f080f0e08170f080e1f09]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos1238 : Checked
    (route true [0, 1, 3, 4, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0c1f1f0b1f080d0f1708270d2f0a090a17171f09091f17081f2708090a0c270d2f0e2f0b17081f0e,
    0x2f0b1708170d1f270817090917171708092f0b271f090a171717081717080b09170f17090b17080a,
    0x012f]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos1314 : Checked
    (route true [9, 13, 11, 5, 0, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x170f08091708170e0c0d1f1f081f17080d2f0937081f17080f0e2f09271f081f090d171709080c09,
    0x012f171f090c1f081717090f080e17171708091708170e0c2f371708091737090e17]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos1501 : Checked
    (route true [6, 4, 5, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0827090a270e1f270817170827091f0e081f0e1f1f1f0808091f27081f09371f0c1f09082f0e0a0b,
    0x011f1f093f1f09081717]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1600 : Checked
    (route true [1, 7, 10, 13, 2, 11, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b1f170b0a271727080b2f0e2f1f090a0e0c2f1f0b2f0a171f08270b3f0a272f091f27080a0e0c0d,
    0x01171f08270b172f080a2f1f0a171f08]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos1724 : Checked
    (route true [4, 5, 6, 3, 8, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e1f1f081f0c1f1f080e0d17170e0f0f090e270f08170c1f0e0d0817171f090e0f0f0f090e080b09,
    0x01270f08170c1f0e271708170e0d27270a2f09171708170c]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos1980 : Checked
    (route true [1, 10, 9, 11, 5, 0, 8, 2, 6, 10, 12, 4, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x013f1f17092f0a2717091f0b1f27080c0e0827170b371f0b1f27082f09370c0e080d]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos2432 : Checked
    (route true [8, 9, 11, 6, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f171f2f09091f0c2f2f2f09092708172f3f1f080b090c0b2f0d0a1f0e]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos2566 : Checked
    (route true [6, 4, 3, 5, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01372f0a]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2590 : Checked
    (route true [10, 0, 13, 9, 4, 3, 12, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1708270e1737090a1f17081f08170e2f1f080a0c17270927082717080a2717080e271f082f0a0c0d,
    0x01270f08]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos2790 : Checked
    (route true [4, 7, 5, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f2f2f090a1f1f081f2f080a1f0c09]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos2818 : Checked
    (route true [13, 12, 3, 2, 8, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e170f082f0e0a27171709080f27082f170f0809080b1f1f0f0808271709170f09170c080b0a090c,
    0x01171708170f080a1727080b1f270a27270f08170f080b0e08171f0b270f0f080b0f08080a093727]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos2844 : Checked
    (route true [3, 1, 11, 2, 0, 12, 10, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x370e080f170809271727080e0c1f270f0908270c17090a1f0f091f0e1f0c1f0927170e0a0f08080d,
    0x012f171f0e2f0e1717080c083709171f08270c0f090a1f0f090f0a1709083f37270a]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos2855 : Checked
    (route true [3, 8, 2, 11, 7, 12, 10, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f090a1f2f081717080a0e2f27090f170809171f080c2f1717090e2f0c0a1f37091f1f090a0e080d,
    0x08170a0e1f170a17090f0f080f090a170f090f17080a0c0f17082f09270c2717090a0e0827170917,
    0x010f17080f0f080a0f17]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3518 : Checked
    (route true [8, 7, 10, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos3577 : Checked
    (route true [9, 11, 5, 7, 5, 3, 8, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f2f1f08270b09171f0908]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos3599 : Checked
    (route true [8, 7, 11, 6, 7, 3, 2, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f081f270927080a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3658 : Checked
    (route true [12, 9, 12, 3, 4, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3969 : Checked
    (route true [2, 1, 0, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1709]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos3984 : Checked
    (route true [3, 1, 0, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f0b08270a09370a0f0f2f090f27170a0f0a090f27170a0f0a090c082f0f2f09080b270a09370a0c,
    0x010f0f2f09270b0f0f370d090f27170a0f0a090c]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos4078 : Checked
    (route true [0, 3, 1, 2, 4, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x370a0b09171f090c2f1f0827082f1f08091f17080c0a1f37090e2f2f1f08091f1f090a370c1f0e0d,
    0x011f0f0817270937080b2f0e2f2f09271f08]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos4527 : Checked
    (route true [8, 11, 9, 0, 12, 3, 8, 6, 2, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137271f17080a0b270c1f270a082f17080e]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4690 : Checked
    (route true [7, 5, 8, 10, 6, 9, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f1f08370b091f272f0a091f27080f1f0937370a0b09080f17090c0a]) (n := 100)
  decide +kernel

/-- 54 leaves below the indicated path. -/
theorem tilePos5144 : Checked
    (route true [10, 9, 1, 7, 11, 10, 1, 9, 7, 1, 3, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6,
      7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a090c0f0f0f09170a090f0f0f09170a090c0b0d2708170a0937080d170a173f092f0d2f080d0c,
    0x0f09170a090c0b0d1708170a092f080d170a3f2f082f0d2f080d170f170f0f0f09170a090f0f0f09,
    0x01170f170f0f0f09170a090f0f0f09170a090c0f0f0f09170a090f0f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos6035 : Checked
    (route true [2, 11, 5, 10, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x01272f0b372f2f080b09]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos6113 : Checked
    (route true [7, 10, 1, 2, 4, 6, 12, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x080b0a0f0f080f0f080b371717080b0a0e0f0f081f0b0f0f080f17080b0a170f08171708090e0c0d,
    0x0b0a17170b2f2f090a0e1f1f091f27080b0c0f0f080f0f08090f17080b0f0f080f0f08091f0f0f09,
    0x010f1f081f0b171708171709]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos6337 : Checked
    (route true [4, 12, 1, 10, 7, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0127372f1f1f0a082f0c0b0927273f2f0a0b090a]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos6591 : Checked
    (route true [4, 12, 10, 1, 0, 9, 11, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01171f170b092f1f2f090917270937171f090b09080a171f0f08092f1f2709090f1709080a0e]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
