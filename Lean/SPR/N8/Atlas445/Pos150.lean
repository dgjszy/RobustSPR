import SPR.N8.Atlas445.Pos144

/-!
# Kernel checks of 810 closed cells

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
theorem tilePos0175 : Checked
    (route true [12, 1, 0, 11, 2, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0260 : Checked
    (route true [7, 1, 1, 0, 5, 1, 2, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos0364 : Checked
    (route true [2, 13, 5, 8, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012727091f0a27082f271f080b1f370b092f1f080a2f2f17080b270a080b171f1717081708090b0c]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos0785 : Checked
    (route true [3, 12, 8, 11, 6, 12, 9, 3, 8, 4, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x170e090d0b270f083f17090b0a1f170f080f0e0b170f080a081f2f0f0a090e0c1717270b0c270e0a,
    0x0f09170f0817090b171f0b0a17170f080b08171f09170a0e1f2f0927270c172f0b093f1f0c171708,
    0x010f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos1706 : Checked
    (route true [6, 0, 5, 8, 10, 11, 7, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080b2717092727092709081f2f0837090d2717092f2f0e2709080b0a173f0937171f08093f0c0a0c,
    0x0117170827091f27]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1781 : Checked
    (route true [12, 7, 10, 1, 11, 9, 6, 5, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x27080908272f270908173708093737090c0a2f172f08092f0c2727093f271f0909081f27080c0a0e,
    0x01372f17]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos1808 : Checked
    (route true [12, 7, 10, 1, 11, 9, 6, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f172f0f0f090c080a271f0f0f09170b080a1f1f2709080c0e]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos1927 : Checked
    (route true [4, 12, 0, 8, 2, 10, 4, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01273f09272f090a2f172708091f2f08173708090a0b273f090e]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos2012 : Checked
    (route true [1, 7, 2, 10, 1, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 58 leaves below the indicated path. -/
theorem tilePos2148 : Checked
    (route true [0, 10, 13, 2, 4, 5, 8, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x170f080f0f0f08080f0f080a090b0f17091f1708270a0f080b0e1f170f080b0f080f0f090e0a0c0d,
    0x080b0f0f080e0a0c170f0a170f0f080b09171717080b17080e270f0f080b270f080e0a170f170809,
    0x01170f1708090f0f0f08090e2f1f0927080a170f080f0f1f080b091727090f080e1f170f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos2268 : Checked
    (route true [12, 0, 2, 10, 1, 4, 13, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171708170a0f0f0809171f0f080e0f093f0a0b1f1f09271708090c1708]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2274 : Checked
    (route true [12, 6, 10, 8, 4, 13, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f081f170808090f0f0a170f090f0f08270a0827170b1f17270b09080d09170f17081f08090c0a,
    0x010f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos2400 : Checked
    (route true [12, 10, 8, 4, 3, 7, 12, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x091f0f0f080a270f080b080f0f08091717083f090c1f170a270f08080f090a170f0827093f0a0e08,
    0x011f0f091727080f090a0f0f092f1f080a0e2717]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos2518 : Checked
    (route true [4, 9, 0, 12, 10, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01172709]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2718 : Checked
    (route true [4, 0, 12, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x271f0f08170a0e172f090e0b1f1f09270e0d27270f081f0d0b1f091f0c091f0f091f0e1f090f080a,
    0x01171709]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2971 : Checked
    (route true [10, 7, 9, 4, 6, 5, 10, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f17082f0a2f1f091f1f080a1f17081f0a0e091f1f0a1f1f083f0a1727090e090d]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos3145 : Checked
    (route true [11, 7, 5, 3, 1, 11, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a171f08270a081f0f0f080a0d1f170a17170a27270a0e08270f17080a0d0b1f270817170a08090a,
    0x01172f0f17081f090e0a170f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3503 : Checked
    (route true [2, 1, 7, 5, 9, 12, 10, 11, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9,
      1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3666 : Checked
    (route true [8, 7, 5, 9, 12, 10, 4, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos3749 : Checked
    (route true [11, 9, 1, 7, 3, 11, 1, 9, 1, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08172f0d370b2f080c0d170a0937080d170a3f2f080d170f17370d170a2f08092f080d170a370d0b,
    0x01170f17172f0d370b2f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3980 : Checked
    (route true [3, 7, 5, 5, 2, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f092f2f090a2f08171f2f172f0d17370d0c1f080927172f0d172f0d0c092f080a0e0d2f08090e0c,
    0x01272f2f09172717370d092f080d09272709080e371f]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos4116 : Checked
    (route true [8, 9, 13, 4, 12, 0, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f272f0a0b2f1f0808270e]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos4141 : Checked
    (route true [11, 5, 7, 10, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08370d09370e2f1708372f0a0b2f17080d2f08270e2727093f270a0b271f09081f270a0d091f0e0a,
    0x01171f09272f0a0b270e270d17270908272709271f0f080a0b271f09]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4322 : Checked
    (route true [8, 3, 9, 13, 4, 5, 0, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012727091f27080c2f0e1f1f082f2f080a2727080c2f0e0837171f080a3f0c1f0e2f370a2f0c080d]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos4807 : Checked
    (route true [9, 11, 7, 5, 8, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f09270b27371f0b37090a08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5178 : Checked
    (route true [8, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5210 : Checked
    (route true [8, 7, 11, 3, 9, 1, 7, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos5270 : Checked
    (route true [4, 9, 1, 7, 10, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x2f080b17370d27080f17370d170a092f080b0c0d170a2f08170a2f0d090f173708170a091f0a080b,
    0x010f1717270d0d170a092708170a1f0d0f2f3f0b0f0a09170a080f1717370d27080f17370d170a09]) (n := 100)
  decide +kernel

/-- 55 leaves below the indicated path. -/
theorem tilePos5307 : Checked
    (route true [10, 1, 9, 0, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f09090f0a0f0f1f0f0a0d090f0a0c0f0f0f0909170a0f0f1f0f0a0d09170a0c0b081f0a090c1f0a,
    0x0a0f0f0f0909170a0c0b081f0a090f0f0f370d090f0f270d0f0a090c0f270d0f0f1f0d090c0b0f0f,
    0x010f0f2f0d0f3f0d0c0f1f0d0b0f0f090f0a0f0f0f09090f0a0c0f0f090f]) (n := 100)
  decide +kernel

/-- 54 leaves below the indicated path. -/
theorem tilePos5558 : Checked
    (route true [3, 8, 7, 2, 13, 4, 5, 0, 3, 1, 9, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b09170f080f0f08170e0b1f0f17080b09170f08080a171f09170e0f08270f0817090f080a0e0c0d,
    0x0f080e0c0f0f08171f0f0808090f17080f0f080f090a0f080e1f170b0f0f08270f08080f0f0f0808,
    0x011717081717090f080e0f170a0f0f080f0b0f0f080a091f0f0f0809]) (n := 100)
  decide +kernel

/-- 52 leaves below the indicated path. -/
theorem tilePos5647 : Checked
    (route true [8, 4, 0, 5, 3, 1, 9, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27080f0f080f0f080f080a0f0f0f0f080f0b0809170f080f0f080b0f0f080f0f080b080a0d0c0e0b,
    0x0f0f0f08090f0f080f080f0f0f0809170f0f080b0f0f080a0f0f080f0a080d0c0e0a170f0f080817,
    0x010f0f080f0f080f0f080f0f1708080f0f0f08080b090c0e]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos5717 : Checked
    (route true [5, 3, 7, 8, 2, 11, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f0f081f0a0f0f080f0f080a0b1717080f27080b090a1717080f0f08091f1708170f08090a0e0c,
    0x0f17080f17080b0f1f08090a0f0f082709170f0827090a0e2f1f092f1f09081f170a090f0f081709,
    0x01170f0a1709170b]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5816 : Checked
    (route true [9, 11, 12, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080a0f0f080f0b1f0f0f08080f0f08090a0c080d0f0f082f0f090a090f0f0f09080f0f08090b0e,
    0x010f0f0f080a0f0b0f0f0f080a0f0f0f080a081f0f0f080f090a0f0f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos6151 : Checked
    (route true [2, 12, 7, 3, 1, 11, 6, 9, 5, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f270b2f37090c370e]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos6370 : Checked
    (route true [2, 13, 4, 5, 7, 3, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x3f270a1f0e2f2708270b3f1f0b2f0e0d0b09272f270a0b1f2f091f1708370a37270a0d270e0b0908,
    0x0127270a3f270b270e0b]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6374 : Checked
    (route true [0, 9, 13, 11, 5, 7, 3, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x370a272727080d0b370e1717082f0b171708270a0c1f17082f0a271f0a0c1f0e0d2f2f0b270b0b09,
    0x0127]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6961 : Checked
    (route true [7, 2, 4, 5, 1, 3, 7, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x27090f0f080a0c0d171f0f1708090c0b0f0f09170a0f0f0a0f0f09170a0c0d17170f0f090a0c0b09,
    0x010f17090f0f080a0f0f0a17]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
