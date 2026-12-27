import SPR.N8.Atlas445.Pos009

/-!
# Kernel checks of 780 closed cells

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

/-- 17 leaves below the indicated path. -/
theorem tilePos0579 : Checked
    (route true [12, 2, 8, 10, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f1f170809173f0b0f170b093f0a1f1f0908271717081708090c1f270f08090e0b]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos0589 : Checked
    (route true [6, 3, 12, 9, 8, 10, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f271f080b272f1f090b1f17080a1717090f0a081f17080f080c09]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos0597 : Checked
    (route true [2, 8, 6, 10, 13, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f0f081f17090b]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos0937 : Checked
    (route true [2, 0, 12, 10, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f2f0c]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos0979 : Checked
    (route true [9, 7, 1, 5, 7, 4, 3, 1, 9, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x2f0d0917080d0c092717081727172f0d090f080d09371f081727172f0d090f080d090c0b0d2f080d,
    0x011f1f2f1f081727172f0d0917080d172717]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos1046 : Checked
    (route true [12, 4, 9, 1, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x090f0f080f0f090a171f090c0d0a0b17170a1717092f1f1717090a0b0a0b09271f17090b370a080e,
    0x012f370b0f0a0f0f093f0a0f0f091f1f0f08]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos1417 : Checked
    (route true [12, 8, 3, 13, 11, 0, 12, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0e08170f0e0f0f09080b091f2f1f09090f080e270f08270f081f0c0f082f0f0e0b091f0f080e0c,
    0x01170f08170e0f0f080f0e0f0f080f0e0d0f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1524 : Checked
    (route true [2, 10, 13, 4, 12, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f080b270a1f09170f080e0c27170b1f0f080e271f08171f0e170a0b271f080e0c0d0817170809,
    0x0137370b2709171f08170e270917]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos1580 : Checked
    (route true [8, 7, 3, 13, 2, 4, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f371f27080a270b092f271f080a0e0c1f1f082f0a270b372f0b0e2f3f0827272f08090a2f0e0c0d,
    0x012f272708082f3f080e]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos1645 : Checked
    (route true [1, 11, 0, 5, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x37082f271f0808170927080d1717082717170817080e171f082708270a0d0c17090b27170b1f0b0a,
    0x010f0f081f0b170a1f17170808170f080a0c0f09]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos1719 : Checked
    (route true [4, 7, 5, 2, 10, 1, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x08271709271708270e080d27090b1f1f0f08082f09271f0f080827091f170f080827090d0b17090a,
    0x011f0f09170f080f0e081727081f1708170e080d17091f170917170e270e]) (n := 100)
  decide +kernel

/-- 52 leaves below the indicated path. -/
theorem tilePos2038 : Checked
    (route true [13, 11, 5, 8, 3, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e2f1717170808170f080e091f0f0f08170e0f17080b09170f080f0f08170f080b090e0a0c0d0809,
    0x0808170f080e091f0f0f080f0e0f0f080b0927170f080f0e090e0a0c1f1717080817271f1f0e0809,
    0x012f1f1f0927091717170808171f1f170e08090e1f17170f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos2144 : Checked
    (route true [5, 0, 1, 3, 13, 2, 4, 5, 8, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f0b09171f080f1f080f0f09081f170e0b090e27170b17082727080b1717091f0f0e0f080b0e0a0c,
    0x010f0f081717080e270b0f0f08170b170f08170b17080e0a1717270f0f080e08]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2232 : Checked
    (route true [7, 11, 2, 6, 12, 10, 8, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b0a090e0f0f0a1f0f0a091f0b0f0f08170a1f27080b0f0f09170f090b0f0f08270f090b0a090e0d,
    0x010f0f090f0f080a170b170f080f0f080b271f0b0f0f0f08]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2533 : Checked
    (route true [5, 3, 8, 0, 9, 13, 4, 7, 3, 5, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01273f081f27080a3f270a0e171f0837092727090a3f0e0c]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2886 : Checked
    (route true [5, 10, 8, 9, 4, 7, 5, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f08270a2f1f0a1f2708171f080a0c0e27170a171f083f0a0c1717082f0a371f091f1f080a0c0e08,
    0x0117]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2978 : Checked
    (route true [8, 9, 4, 13, 5, 10, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f091f0f080a0c37270a171f090a3f2f0a1727090a0c0e2f370a270f081f0f080a27270a0c0e0d0b,
    0x011f0f08270a1727093f0a0e1f1f0a27270a0e0d2f170a17]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3175 : Checked
    (route true [13, 11, 5, 3, 5, 9, 7, 1, 6, 4, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos3239 : Checked
    (route true [4, 7, 12, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090f1f090b0e0a0d0927170917093717090b170f0909170f0817091f17091f090b170f09090a080e,
    0x092f170917090b0a170f0917093f0b171f081709172f081f090b0a0f0f091f1f090a0f0f091f0f17,
    0x01170f0a17093717090b1f0f0917]) (n := 100)
  decide +kernel

/-- 54 leaves below the indicated path. -/
theorem tilePos3259 : Checked
    (route true [7, 12, 10, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0917090a1f17092f090f170817090a0f0f0a270909170f091f090f0f09091717091f090a080e0c,
    0x0a0b170f0917090a0d0f17092f0a090f0f0a0f0f08092f09170f0f090b17090a080e170f0a27090f,
    0x010f0f0a17091f0f0917090a3f170a0f0f090f0f090a0b170f090f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3568 : Checked
    (route true [8, 7, 10, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3676 : Checked
    (route true [12, 9, 12, 3, 11, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos3689 : Checked
    (route true [5, 3, 4, 9, 1, 7, 10, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f170a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3707 : Checked
    (route true [0, 5, 9, 12, 10, 4, 9, 1, 7, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f37092f0a]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3724 : Checked
    (route true [2, 1, 7, 10, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717370d27080d]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos3727 : Checked
    (route true [3, 11, 9, 1, 7, 10, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08170a0937080f173f2f080d170a093f080b0c0d170a093f0f0a080d170a173f170a2f0d2f08090d,
    0x01170f170f173f0d2f08170a0937080f173f27080d170a093f080b0f173f0d2f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4250 : Checked
    (route true [6, 5, 1, 3, 0, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b2f082f2708090a2f37092f0b2f1f270f080a0d3f0b1f0e3708171f2f0a270b0d271f0808090a0c,
    0x012717082f1f081f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos4405 : Checked
    (route true [7, 9, 4, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170f09171f0809081717090c0a2f2f091f1f09170f09091f1f0a170f0a0908173f090c0a0d370b09,
    0x010f270937171f09090a17270817171f09090a0d1f1f090b1f1f091f2f081709]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos4634 : Checked
    (route true [5, 13, 9, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f09]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4901 : Checked
    (route true [7, 1, 9, 4, 0, 5, 10, 1, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f080f0a170f0a0f0f0f08090f0a09170f0a0f0f0f09090f0a090c1f0f2709090b170a0d]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos5390 : Checked
    (route true [12, 4, 3, 8, 0, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f172f080a2f17090a2f0b2f2f170908170b272708270b0a0e]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos6243 : Checked
    (route true [4, 9, 7, 3, 1, 4, 6, 5, 3, 9, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a091f2f0b2f0a1f1f0b1f0a09081f1708270a0e171f09271f080b2f1f080a1f2709270a08170e0d,
    0x01271f0b2f27090a2f1f0b2f0a0d27170b2f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos6388 : Checked
    (route true [12, 3, 8, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x27272f0a0a0e27271f08370b172f0a0809272f0a271f082f1f0b0b091f1f1f0a0b080a17270a0e0c,
    0x01172f0a272f0b27081717080b091f370b1f170a1f170b0b092f2f1f080b080a]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos6666 : Checked
    (route true [8, 9, 4, 6, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0117270a170b271f372717080b090a0c1f3f3f0b0a1f2f1f1f0b0b1f080a0c0d1f0e]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6691 : Checked
    (route true [12, 10, 7, 1, 9, 4, 13, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x010f0f0f080a271f0f0908270b0f2708270b0f270809170f0a0f170a0b17170a09080a0c]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos6698 : Checked
    (route true [8, 13, 4, 2, 5, 10, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01170f0a2717170a3f0a0917170a0d0b]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
