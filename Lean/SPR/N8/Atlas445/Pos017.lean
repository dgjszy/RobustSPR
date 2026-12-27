import SPR.N8.Atlas445.Pos011

/-!
# Kernel checks of 763 closed cells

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
theorem tilePos0050 : Checked
    (route true [12, 0, 4, 9, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5,
      4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos0415 : Checked
    (route true [2, 4, 5, 7, 1, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0127170e2727170e0817090b]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos0765 : Checked
    (route true [2, 8, 5, 10, 7, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f080f0a0f0b0f080f270f17080a0c2708170b1717080f080a1f0f17080917080d170b1f270b080c,
    0x0117]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos0974 : Checked
    (route true [10, 7, 1, 2, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x010f0f0f0f0f0b090d0c]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos1007 : Checked
    (route true [1, 11, 6, 5, 9, 3, 8, 7, 0, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01271f080f0a1708172717080c1f0e2f271717080b170a0c370e0d2f0f0e081f0f080a0b]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos1304 : Checked
    (route true [2, 12, 6, 4, 8, 10, 11, 13, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f2f1f080e2f0d370a0c1f27082f0b1f0a09172f1f0a1f080e1f0d270a08272f1f2f0809270b0e0b,
    0x011f2f270b0e2f0a]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1313 : Checked
    (route true [12, 8, 2, 13, 11, 5, 0, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a171709170e17080e1f0f17090e27080b1f1f09270e17081f1f090a1f171709090b1f2f0a0e0c,
    0x011f1f0f081f090e1f08170f081f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos1804 : Checked
    (route true [2, 6, 12, 0, 10, 1, 11, 9, 6, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080f17080b271f170f0a0b090e171f0b0f1f0b0a1f1f082f0c0e0d08272727091f1f08270e08090c,
    0x01372f0e0f0f0a0f17080b091717081f0e1f170b2727090e090d0f0f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos1926 : Checked
    (route true [9, 11, 13, 5, 0, 8, 2, 10, 4, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01373f08370e272f082f3f0908371f270808370e0d09271f3709081f2f2709370e08090b]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos2077 : Checked
    (route true [4, 5, 7, 9, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x271f090a1717080e0d0837170909171717080f1f0809080f1f08090b0f17081f090f0f081f090b0e,
    0x01171f082f0f170809171709]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos2140 : Checked
    (route true [13, 4, 5, 7, 9, 1, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09080a1f170917091f1717080f09080f170f0e081f090b0a0e0d0c080f270809170f09170917090b,
    0x17170f09170b080a1717090f0f080f0f080b27090a0e270f090f17080f17081f170a0c0f1f080b1f,
    0x011f0f1708270f09170b0e1f090f0f08]) (n := 100)
  decide +kernel

/-- 57 leaves below the indicated path. -/
theorem tilePos2237 : Checked
    (route true [0, 5, 4, 9, 1, 10, 11, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f080f09080c0f0f080f17081f0a0f0f08080f0f0f0e080f091f0f09080d0c0a09170f0817090b,
    0x090f0f08170a0f170827170908090f0f0817170f0808090b0a0d0e0c0f0f080f0f0f08080f09170b,
    0x013f1717080837170f0808170f1708081f0f081f2f0f0808090a17171717081f0b08]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos2405 : Checked
    (route true [4, 0, 5, 10, 8, 11, 3, 7, 12, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17170a37170a081f270a0d17170a27170a081f270a0d0b17090a1f370a170f08091f0f080f090a0e,
    0x01271f3f080a2f0d1f170809]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2576 : Checked
    (route true [8, 7, 2, 13, 11, 3, 5, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271708270a170e2717081f0a2f0e172f09370a270e0c3f1f0a2f1f0a0c270e0d0b]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2751 : Checked
    (route true [4, 9, 6, 5, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01172f2f0a09]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos2835 : Checked
    (route true [12, 10, 8, 2, 11, 7, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b080a37270a0f1f08090c0f1708270e0f2f08090f17081f0e0f1708090a171f091717090a0c0e08,
    0x0137370a270917171f0e0817092727170f09]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2920 : Checked
    (route true [11, 6, 12, 3, 0, 9, 4, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f270a2f370a0b27270a0827370b272f08092f1f08080a]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos3028 : Checked
    (route true [3, 1, 2, 4, 0, 12, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0827091727170a0817090a0c1f0f0f080e170a1f0f0a27170a0b0f080f090f0f0e0a0c0f08080d,
    0x1f0a0f271f0a370a080f090f2f080a0c170f0e0f09170a0817271f0a0827170a0a271f170a2f1f0a,
    0x01170f0a]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos3235 : Checked
    (route true [2, 13, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01372f0a27091f170a1f092f17082f1f090b2f370b0a2f0f0a090d0c3f0f0a371f0b270a17090c0b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3414 : Checked
    (route true [12, 9, 12, 3, 4, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7,
      4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3467 : Checked
    (route true [13, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos3633 : Checked
    (route true [4, 9, 1, 7, 3, 11, 1, 9, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f08370b2f080c0d170a093f080d170a3f2f0b2f080d170f173f0d170a2f08092f080d170a370d0b,
    0x01170f173f2f08370b2f083f]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3735 : Checked
    (route true [2, 1, 7, 3, 4, 1, 9, 1, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173727082f0b0d]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos3871 : Checked
    (route true [2, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x012f17172f0d1717270d090b27080d09]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4253 : Checked
    (route true [5, 8, 3, 0, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x270809371f080b270e0e3f1f1f2f080a171f27080a2f0d082727080b091f1f2f17080a1708090e0c,
    0x01272f271f08090a1f2f2f090a082f27080b270f08171f17080d]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos4308 : Checked
    (route true [6, 4, 5, 0, 3, 1, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f17081f1f0809170e272f090a]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos4453 : Checked
    (route true [10, 1, 0, 11, 7, 2, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a1f272709090c370d3f270f080a270d0f1709170a0c0e0d171709270a1f2708270a1727090e0d0a,
    0x01170f09170f090a1f2f0917170a090c170f09170f080a0f17093f0a0c0e270f0f09]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos4871 : Checked
    (route true [10, 6, 4, 12, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0a2f2f0909080f3f0f0f08090a0d171f0917170a092f1f09171708091f170a2f1f08090d080a09,
    0x010f1f1f080a170f1f08091f0f08370a08170f17080a0d0a170f0f090a17]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5279 : Checked
    (route true [11, 9, 1, 7, 3, 4, 9, 1, 7, 3, 11, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6,
      7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170f173f2708172f0d27080b3f27080f3f092f080b0c2f080d170a0937080d170a3f270d27080d0b,
    0x01170f173f3f0b3f3f0b0c2f080d170a0937080d170a3f0d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5400 : Checked
    (route true [12, 5, 3, 1, 7, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos5489 : Checked
    (route true [11, 2, 10, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0f0a0f0f0a0f090f0f080a0e0c17170a1f1f08271f0a170f080a1f170a090c0e0d]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos5596 : Checked
    (route true [4, 9, 6, 5, 3, 8, 2, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f1f0a0b171f091f1f091727080a0b2717082f1f0a2f1f0a0e0b0809]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos6561 : Checked
    (route true [7, 2, 11, 5, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0c1f1f0a0d1f272f370d08092f170b172709270b080a1f2f1727080a090c1f27370a081f0c0d0b09,
    0x01170f2f080b1727270a09171f2f09090a171f170a09]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos6834 : Checked
    (route true [0, 2, 4, 6, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x08080b091727093f1f27081f1708080b090a271717081f17080a090e2f1f17081f17080a090c0d0b,
    0x080a27170f0f080b0f0f080e09170f08172717080b090a1f371f0a090c2717082717081727082717,
    0x0137270a2f17]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos6838 : Checked
    (route true [8, 7, 2, 4, 6, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x01271708370a27170b17170f0f080b090a1f270a0c1f0f08270b1f1f2717080b090a1f370a0e0d0b]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos6938 : Checked
    (route true [4, 5, 9, 1, 10, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x010f17170809171708270f1f090b090a0f272708091717083f1f171708090b090a08]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
