import SPR.N8.Atlas445.Pos106

/-!
# Kernel checks of 807 closed cells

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
theorem tilePos0067 : Checked
    (route true [2, 4, 5, 1, 0, 9, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0206 : Checked
    (route true [8, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos0387 : Checked
    (route true [4, 9, 12, 8, 7, 6, 12, 10, 13, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0e2f0c2f0a091f2f2708370a1f0c0e272f270b270c370a270f0f080b172f090d2f0a1f0c080e090b,
    0x011f17081f0a3f371708]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos0407 : Checked
    (route true [5, 4, 2, 8, 3, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x080c270a08091f2f080b2f1f17080c1f2f090d2f1f0c08270e37272f2727270a0c0908270e090b0e,
    0x01272f08371f1f17]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos1614 : Checked
    (route true [1, 7, 3, 13, 2, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0a0c2f37270b0e270b172f170b08170b371f17093f0b080e2f1f0b270b2f1f0927270b0b0e0a0c0d,
    0x012f2f0f1f08170b0e0a1f0f2f080e0f0b2f270a170b171f1709081717090b0e]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1796 : Checked
    (route true [8, 12, 7, 11, 2, 6, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b091727090a2f0b171f2f0b09170f080c1f17081f08270c0a1f270c371f1708083727080c0a0b0e,
    0x011f1f1f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1883 : Checked
    (route true [12, 10, 7, 4, 5, 9, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2025 : Checked
    (route true [1, 10, 2, 13, 11, 5, 7, 1, 3, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011717170808]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2375 : Checked
    (route true [8, 0, 11, 3, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f3f0a370b270d]) (n := 100)
  decide +kernel

/-- 51 leaves below the indicated path. -/
theorem tilePos2563 : Checked
    (route true [13, 11, 3, 7, 12, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a2f2f270a081717080a0e0c0d0b1f170a0908270f1f080b270f0a0f2708170a0b080f0f08090a,
    0x0f1f08170a0f1f08170a0e0c0d170f0a0f0f080f0a0f1708170a2f090e0c0f1f08270a2f1f0a0f17,
    0x01170f0a27170a0b1f0917270e0f0f080a0f0f080f0a]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos2599 : Checked
    (route true [8, 7, 9, 13, 11, 3, 12, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f0e170f08170b1f17080e0c170f081f0f080a171f0a0e1727092f0837270b0a2f1f080e0c0d0b,
    0x01170f08170a2f1708370a0c1f370b1f0f080a2717082f0a270e0c0d]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos2608 : Checked
    (route true [6, 11, 5, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f08270b27081f1708171708270d091f080a1f0e]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2689 : Checked
    (route true [7, 3, 1, 13, 4, 12, 3, 8, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1717093f0e081f37090f1f080b3f0e2f1f2f090a1f0e0c0d]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos2723 : Checked
    (route true [2, 11, 6, 5, 3, 8, 9, 11, 0, 12, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x01271f1f08092f0f0e0f0f0e09271708171f08090d0b0f0f080f0e08]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos3090 : Checked
    (route true [1, 4, 13, 12, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f081f0a080f0f08270a17172f0808172f0b0a0c3f370a170f0a172f09171f090a0e0c080d0b0a,
    0x1f2f17080a080f17081f1708080b0f0f0a170f0a082f0f090f0f080a1717090f0f080a080d170f0a,
    0x0117172f080a]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos3187 : Checked
    (route true [10, 9, 7, 8, 6, 4, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1727091f3f1f08090b270c1f2f080a0d09271727090b272f080a3f2f09272f090a09081727090c0d,
    0x01170f0a1f0927170a0f0f090908372f090c172709270a27]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos3567 : Checked
    (route true [10, 11, 9, 1, 7, 10, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d170a2f080937080f173f0d2f08170a0937080b0c0d170a093f0f0a080d170a173f270d2708090d,
    0x01170f170f17370d170a2f080937080f17370d2f08170a0937080b0f1737]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3814 : Checked
    (route true [8, 7, 3, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos4221 : Checked
    (route true [9, 13, 4, 12, 10, 8, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0a0b1f2f082f0a1f1f091717090a37270a0c171f091717090a270f082f0a0e172f090c0d0b0908,
    0x0127270a172f09171f09370a0b091f2f0837]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos4257 : Checked
    (route true [11, 13, 5, 1, 10, 0, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271708371f170b0a172f17080a0d272f1f090a09171f1f090a272f08092727090d080a]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos4370 : Checked
    (route true [11, 7, 8, 3, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01172f08270927271f092f0e0837091f27090e2f0b0d]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos4772 : Checked
    (route true [13, 9, 4, 5, 10, 13, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f27083f0a2f170a1717090f1f080a0c171708370a272f081f2f080a0c0d0b]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos4787 : Checked
    (route true [11, 0, 5, 1, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f0827091f1f0a2f370a08171f08090a]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5091 : Checked
    (route true [0, 3, 4, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f08270a09]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5151 : Checked
    (route true [2, 1, 7, 4, 3, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717092f0d27080d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5264 : Checked
    (route true [8, 7, 3, 11, 1, 9, 7, 3, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos5638 : Checked
    (route true [0, 9, 4, 6, 5, 3, 8, 2, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e170f080f0f080f0f080a0c0f0f080f0f080a0f0f080f0f081f170a08091f0f2f0b090a0c0e0d0b,
    0x010f0f080f0f080f0f0f08090c0e372f0f080e0a0f0f0a0f0f0a0f0f080f080f0f090a0c]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos5648 : Checked
    (route true [11, 0, 5, 3, 1, 9, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f17090f0f0817081f0f08170917080a0e]) (n := 100)
  decide +kernel

/-- 61 leaves below the indicated path. -/
theorem tilePos5695 : Checked
    (route true [5, 7, 1, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f0f09170f090b0a0f0f091717090a090f0f0a17090f0f09090f0f09170f090b2f090a080e0c0a,
    0x17080b0a170f0f090a090f0f091709171f0b17090a080e0f0f0a0f090f0f09170f090b0a0f0f092f,
    0x0f0917090f0f0f090a170b171f0f090a1f0b3f090e0c0f0f092727080f0f080b0a0f0f090f0f090f,
    0x0127]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5728 : Checked
    (route true [1, 2, 11, 12, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170f091717080a0c0d0f170a0f0f09170f090a0c0f0f080f0f080a2f0f090f0f080f090a0c0d0b08,
    0x011717081717080a0f1708170f090a0b2f1f082709170f0a]) (n := 100)
  decide +kernel

/-- 51 leaves below the indicated path. -/
theorem tilePos5729 : Checked
    (route true [3, 0, 8, 2, 11, 12, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f08090f0f080f0f08090b0f0f081f090e0f0f080f17080b1f0f270808090f0f081f090e0a0c0d,
    0x0e0f0f080f0f08091f17080e0a0c0f0f080f0b1709170f090e170f0f080b2f091f17090e0a0f0f08,
    0x010f0f08170917170817090a0f0f080f0f08090f0f08]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos5882 : Checked
    (route true [5, 10, 7, 1, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012f2f092f2727270809080e370a2f0b17270917270937270b09082f270b0a0c]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6213 : Checked
    (route true [4, 2, 12, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x3709272f272f08091f0d0b09370a1f1f2f090b2f0d272f08372f1f08091f27090d0b092f2f080a08,
    0x011f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos6256 : Checked
    (route true [1, 3, 9, 7, 4, 6, 12, 3, 9, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0e171f0b2f27080a1f1f08270b0917270b271f080a0f0f0b170a09081f0f081f27090b170e0e0d0c,
    0x010f170b0f0f080a0f0f0b1717080a0f170b0f0f090a08170f081f0a]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos6368 : Checked
    (route true [9, 13, 11, 12, 0, 3, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0c0b171f082f0a27170a371f0a0c0d27270b1f0b0b09371f0a270e37170e2f1f270b093f0e0d0b08,
    0x011f1f0a2737]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos6672 : Checked
    (route true [13, 10, 5, 0, 2, 4, 13, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01171709270a3f1f170a271f0a0b1f170a080e1f170f081f17080b270f08080e0a0c]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
