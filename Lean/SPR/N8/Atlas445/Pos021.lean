import SPR.N8.Atlas445.Pos015

/-!
# Kernel checks of 707 closed cells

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
theorem tilePos0083 : Checked
    (route true [12, 1, 0, 2, 4, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos0529 : Checked
    (route true [2, 8, 6, 5, 4, 3, 2, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01172f09170c1f0f082f0e2f0f0e0c271f0f080e1f27081f2f0b0e091717092f0b170e0c0d0b]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos1222 : Checked
    (route true [0, 5, 2, 10, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01370f2f09092f17092f080c]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos1430 : Checked
    (route true [4, 5, 8, 0, 2, 10, 13, 11, 7, 12, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f27082737090b1f1f0837171709080b0a1f17080e]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos1578 : Checked
    (route true [5, 1, 7, 3, 13, 2, 4, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f091f0a270b1f2f082f0b2f370b0a0e272f1f09083f0b2f27270b080a3737092f172f080b0a0e0c,
    0x0137]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos1769 : Checked
    (route true [5, 0, 11, 2, 6, 5, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f17082f0b2f0a2f1f0827081f0c2f1f2f3f0b0e091f1f0827080c0b37271f2708090b0a0e]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos1816 : Checked
    (route true [11, 2, 1, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01170f090f0a]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2046 : Checked
    (route true [10, 9, 13, 11, 5, 0, 2, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1709270e0f081f0e170f091f0e0f08170f080e1717090f0e0c0d1f0f080f0e090f08]) (n := 100)
  decide +kernel

/-- 50 leaves below the indicated path. -/
theorem tilePos2273 : Checked
    (route true [5, 6, 10, 8, 4, 13, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f081717080b0e0f0f08170b1f1708170f0f0a090b0e0d081717081f0f17080b173f0908090c0a,
    0x0b080c090f0f080f0b0f0f090f0f080b090f0f0a0f0f080b0f0f0a0f1f080f27080b0e090d0f0f0a,
    0x01270f17080f0f0f080f0f080b0a080f2f08171f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos2284 : Checked
    (route true [10, 13, 11, 5, 0, 8, 2, 10, 4, 5, 0, 8, 6, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0937170f090b1f1f090c082f1f0b17270b171f080e172708170e0c080d171708172f08270908090a,
    0x01371717090f1f080e0f1f082f0e2f1f0b0c0d081f1727081f0908091f17]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos2483 : Checked
    (route true [5, 3, 13, 8, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01273f1f270927170808370d370c0b270e0927273f27081f0e2f0d0b090a270c]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2864 : Checked
    (route true [12, 3, 1, 11, 12, 6, 3, 8, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171709272f090e2717270e170b37370e0c092f371f0e2f270c0b171f080c090e08]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos3097 : Checked
    (route true [9, 8, 11, 13, 2, 5, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x370a1f1f0a0e2f0d1f270a371f17090a0c2708270d373f0a2708270d17272f0a092f0d0c0e0b1f0d,
    0x0127]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos3202 : Checked
    (route true [1, 4, 6, 3, 5, 5, 9, 1, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27172f0d0909271f2f09090b0c2f27172f0d093f0b092f27172f0d0909273f090b0c0a2f080d2708,
    0x01172f27172f0d091f2f090b092f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos3247 : Checked
    (route true [13, 4, 7, 5, 10, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f09090f0f090a0f17081f0a1727080927270a0f1f09270a3f2f0a090e0d1f1f09171709090a0b,
    0x010f0f09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3480 : Checked
    (route true [8, 7, 5, 9, 12, 3, 4, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6,
      7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3729 : Checked
    (route true [8, 7, 10, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3759 : Checked
    (route true [8, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos3787 : Checked
    (route true [3, 4, 9, 1, 7, 10, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08170a0937080f173f27080d170a093f080b0c0d170a093f0f0a080d170a173f170a270d2f08090d,
    0x01170f170f173f0d2f08170a0937080f173f0d2f08170a093f080b0f173f0d2f]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos3845 : Checked
    (route true [11, 7, 10, 5, 9, 1, 0, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2727080f0a0d090f0f2727080f0a0d090c0f0f1f0f0a0d090f0f1f0f0a0d090c080b0f0a09093f0a,
    0x0f170f0a0f0a0d090f0f170f0a0f0a0d090c0f0f0f0f0a0f0a0d090f0f0f0f0a0f0a0d090c080f0f,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4299 : Checked
    (route true [5, 10, 8, 2, 4, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09270809372f270a090d2717080c2f0e270f082f270a093f0c1f0e0a172f092717080a2f0c1f0e08,
    0x011f2f09272f]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos4569 : Checked
    (route true [7, 12, 3, 8, 9, 4, 0, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f2f0827090a272709272f082f0b0a0c2727091f27093f0b0a2f272708090c0e]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4628 : Checked
    (route true [4, 0, 12, 8, 10, 6, 9, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x370a0e273f0a2f2709082717080d1f1f17080a1f1f17080a0e271f1f080a081f1f17080a0d0b090a,
    0x01273f092f172717080b0a2f17080c27172f090b082f1f080d1f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4691 : Checked
    (route true [0, 12, 8, 10, 6, 9, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a272f092f3f0a080b1f1f091f270908373f093f3709171f090e080b090a2f1f08171f1708090a0c,
    0x011717083f1f270808093f271f1f0808090b17170837]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos5007 : Checked
    (route true [3, 11, 9, 1, 7, 10, 4, 1, 9, 1, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080f3f092f080b0f3f2f08170a0937080f172f0d092f080b0c0d170a093f080d170a173f2f08090d,
    0x01170f170f3f2f08170a0937]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos5092 : Checked
    (route true [2, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717092f0d1717092f0d0c27080d]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5164 : Checked
    (route true [0, 4, 10, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272f08270a09]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos5565 : Checked
    (route true [11, 5, 7, 3, 1, 9, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f170f0f0a0a1f0b082f091f27170f0f080b0a080f1708090e]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos5818 : Checked
    (route true [1, 6, 11, 2, 5, 10, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f081f0a17170a1717080f09081f1f0817090a0b]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5862 : Checked
    (route true [12, 10, 13, 7, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090b0e0c172f080f0f0a0f0f080f0f080a0f0f0a09170f08170a0f0f080f0a0f0f0a090b0d0e0c0a,
    0x01270f0f0a271f0a17090f0f0a0f0f08]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5873 : Checked
    (route true [7, 10, 1, 9, 4, 12, 10, 0, 1, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x1f2f080b1f1f080a3f2f081f17080a370e0e2f2f09270a370e0c1f1f082f0b270a3f0e2727080c0d,
    0x012f272f0808]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos6091 : Checked
    (route true [5, 7, 10, 1, 2, 11, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x27170a082f170a091f2f170b080b0a1717080f0f08091727080b0f0f082f09171f082f090b0a0e0c,
    0x081f0b0a2f0b2f17091717080a172f080b0e2f1f093f090f0f081f0b1f170b09081727080b171708,
    0x010f0f0817091f0b0f0f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos6323 : Checked
    (route true [8, 5, 3, 7, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01271f0e]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6499 : Checked
    (route true [9, 11, 6, 5, 10, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f17082f1f1708370b172f0b0e172f0a1f0e081f270b27080d0a09]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6631 : Checked
    (route true [1, 3, 5, 7, 2, 4, 13, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0d1f1f080b271f08271f0809270d08271f0a2f2708092f1f090b2717082f091f1f081f090b080a0c,
    0x01271f08371f17081717080b0e0a1f1f082f091f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos6648 : Checked
    (route true [13, 5, 4, 0, 3, 1, 2, 4, 6, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0b092f17082f0a2f270a2f0e0b08372f1f0b0b27170a1f27082f0a0b0917270927170a270e0b080a,
    0x01172f093f0b1f0e1f27082f0a370e27271f2f081f0e0c0d]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
