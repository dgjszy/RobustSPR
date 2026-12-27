import SPR.N8.Atlas445.Pos155

/-!
# Kernel checks of 803 closed cells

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
theorem tilePos0020 : Checked
    (route true [12, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 67 leaves below the indicated path. -/
theorem tilePos0112 : Checked
    (route true [11, 5, 1, 0, 9, 4, 5, 0, 1, 9, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d080a,
    0x0d090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f0f17090f0f0f09090a0f0f0f09090f0f0f09,
    0x0f0f0f0f0f090f0f0f09090f0f0f09090a0c080d090f0f0f0f0f090f0f0f09090f0f0f09090a0c08,
    0x010f0f0f0f0f09090f0f0f09090a]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos0162 : Checked
    (route true [9, 11, 5, 1, 0, 9, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3,
      1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos0698 : Checked
    (route true [5, 9, 7, 8, 10, 4, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0b0a0f0f08270a093f0b1f270817170809271f090b0e1f2f08171f08091f1f090e17270827090b0c,
    0x013f1f0b1f17]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos0743 : Checked
    (route true [9, 5, 1, 4, 0, 1, 0, 5, 1, 3, 1, 5, 0, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0a0f0f0f09090c0d080a0d0f0f0f0f0f0f09090d080f0f0f0f0f09090d080a0d0c08090a0d0c0809,
    0x0a0d0f0f0f0f0f090f0f0f090f0f0f1f090d080a0d0c08090f0f0f0f0f090f0f0f0f090f0f0f0909,
    0x010f0f0f0f0f0f09090f0f0f0909]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos1275 : Checked
    (route true [6, 4, 12, 8, 10, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2717080a]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos1602 : Checked
    (route true [6, 9, 11, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f27273708090a170e09]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos1671 : Checked
    (route true [13, 12, 10, 9, 8, 11, 0, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f080f0b17091f0f082f170f080c0b271f090a0f0f08170b0f0a090c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos2328 : Checked
    (route true [3, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos2366 : Checked
    (route true [8, 0, 9, 1, 0, 4, 3, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos2679 : Checked
    (route true [7, 2, 13, 4, 7, 12, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01371f0a170f0a27091727080f17080a171708270a270e0c0d0b17170a09]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3185 : Checked
    (route true [5, 3, 9, 7, 8, 6, 4, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171f091f080b1f0c0a090d2f272709272f080a2f082f0c0d2f27092f27090a09080d1f172709090c,
    0x012f272f1727080b2f0a27370937082f0c1f1f0927080b273708]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos3192 : Checked
    (route true [2, 8, 0, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17170908170e371f0a090d0c2737270a1f090d0f1f0a1f092f1f0a1f0f080b2f082f0f09090d0c0b,
    0x013f2f0a370917170a0f0f08092f370b1f2f0b0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3465 : Checked
    (route true [8, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos3833 : Checked
    (route true [0, 5, 2, 4, 5, 7, 10, 8, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f27090a1f2f17080a27271f090a0b0c27370a09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3875 : Checked
    (route true [2, 12, 9, 7, 1, 4, 3, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4031 : Checked
    (route true [4, 9, 1, 7, 10, 4, 1, 9, 7, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0d0d170a2f08092f080d170a370d170f17172f0d172f0d0c27080d170a0937080d170a3f0d0b,
    0x01170f17]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4118 : Checked
    (route true [2, 13, 11, 12, 0, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27092f0a270e08272708270a37270a080d0b2f170a2f2708082f170a371f0a081f1f08270a0d0b09,
    0x01271f08270a2f1f0808270e3f2f0b3f0a3f0e27]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4155 : Checked
    (route true [11, 12, 7, 8, 3, 9, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f271f080d272f09083f2f27080d09171f0837090b1f2f1708090e]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos4179 : Checked
    (route true [8, 10, 0, 9, 4, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f17171f08090a270d]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos4309 : Checked
    (route true [13, 4, 5, 0, 3, 1, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e0c272f0a2f370a1f0e0c0d080b1f170a17170a0b091f1f083f0a17170a3f1f0a080b37270b090a,
    0x01170f0a171f082f0a081f1f082f0a37270a270e080d2f170b1f170a271f0a2f]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos4534 : Checked
    (route true [10, 13, 2, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f2f2f1f080909271f2709090a371f0a0d1f0c]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4818 : Checked
    (route true [3, 8, 6, 2, 4, 5, 10, 13, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0c1f27082f1f2f08080a172f0927171f08090a0c082f2f2f080a27172f080a0c2f2f27090a080d,
    0x01270f17080a3f0f0f09]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos5325 : Checked
    (route true [0, 10, 4, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f2f0f2f0d0f0a08090f2f0f2f0d0f0a08090c2f0f0f270d09080f2f0f2f0d08090c0b1f0a091f0a,
    0x010f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5359 : Checked
    (route true [5, 4, 7, 3, 8, 2, 4, 5, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f1f081717080b091f1f0a2f0827170827080b27170a2f08090a1f2f170809271f2f0b090a170e0e,
    0x01372708270d271f080b]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos5393 : Checked
    (route true [2, 13, 5, 4, 10, 8, 0, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01172f092f1f08370a0b2f2709271f0a0b0917170a3f2f0a0b1f1f082727080b0908]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos5485 : Checked
    (route true [1, 6, 12, 4, 2, 10, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f0a0f0f081f0a0f0f080f0a0f090b0c0f0f08372f0f0a0b0c0a]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos5921 : Checked
    (route true [7, 5, 10, 1, 2, 4, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x271f08091f370908272f3709080b1f1f092f2f080827271f09080b0a2f3f08170c0c2f2708170c0e,
    0x0127]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos6073 : Checked
    (route true [2, 13, 11, 5, 0, 10, 1, 2, 4, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x01372f2f083f080927270b1717083f0b091f17082f0e271f270b090d080b]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos6147 : Checked
    (route true [2, 5, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f1f09272f270c092f0e270a0e]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos6407 : Checked
    (route true [12, 3, 1, 7, 2, 4, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1717091f1f090b3f1f1f09091f2709271f09091727090f2f08270a090d0b080a0f2709172f090a0c,
    0x011727091717090b1f2f0837270a091727092f3709090b08]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos6438 : Checked
    (route true [0, 9, 4, 6, 12, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0c1f1708270a17170a0c0e2717081f0b2717082f1f080a0c2f17081f170b0a1f1f270a090c0e0b0d,
    0x01271f0a170f080a1f0f082f0a0e2f170b171708170b0e0b171f0b170f080a271708370a]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos6442 : Checked
    (route true [9, 11, 6, 12, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x27170b0e0b0d1717090f0f080a170f080b170f082f0a2f170a1f0f08370a0c0e271f091f0b0b0d08,
    0x0f0f0b0f0f080a091717080b1f1708270b271f170a090e0f0f08170a170f0a171f083f0a0c0e092f,
    0x0127370e2f0b]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6446 : Checked
    (route true [9, 4, 6, 5, 10, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x080a1f1f0a0c1f1f0a0e090b2f1708271708271f1f0a09270c0b271f080e090d2f372f0a0b370e08,
    0x011f372f0a091f1f0a171f091717]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos6754 : Checked
    (route true [7, 4, 12, 9, 1, 10, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x010f1f0a271727090a090f27092f1f172708090a090b]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos6895 : Checked
    (route true [0, 11, 13, 2, 5, 10, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x1f0f081f0a090c0e0d0b1f17080f0f0a2f0f08270a0e170f082f0a170f08170a3f170a0c0e0d0b0a,
    0x0a0f0f08170a0f0f080f0a0c0e0f0f08170a0f0f080f0f080a0c170f0a170f0a0f0f080a092f0f08,
    0x011f17082f0a0f0f0817]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6949 : Checked
    (route true [9, 13, 4, 5, 3, 0, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f0f0f080a0f1f0a080f0f080f0f0817170a17090e0a170f0817170a0f080a080d0c090e1717080b,
    0x010f1f0a1f1f1717080a0c0f0f081f08]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
