import SPR.N8.Atlas445.Pos132

/-!
# Kernel checks of 737 closed cells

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
theorem tilePos0018 : Checked
    (route true [7, 11, 9, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos0153 : Checked
    (route true [9, 4, 5, 1, 0, 2, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos0298 : Checked
    (route true [1, 9, 4, 12, 7, 11, 3, 2, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x013f1f0e172f1f270b27090c081f090b27171708272f2f0e0c0b082f090d]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos0811 : Checked
    (route true [12, 3, 7, 1, 9, 11, 7, 5, 7, 2, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01172709271f090a0f081f09171709171717090d170b0b2727090a0f0827090c]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos0852 : Checked
    (route true [1, 10, 11, 9, 0, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01272f0b1f092f0f081f092f0a1717090e0c2f2f0b1f090d2f1f081f091f0d08272f0c0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1158 : Checked
    (route true [12, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1431 : Checked
    (route true [11, 5, 8, 0, 2, 10, 13, 11, 7, 12, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x2709083f2709090b1f17091f27083709082f17092f27091f0e27170909080b0a2f37092f27090a0e,
    0x011f17091f2f081727080908171f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos1587 : Checked
    (route true [5, 0, 3, 1, 13, 9, 4, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f1f08270b092727082f080e272727082f0e272f080b09271f080e0c]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos1787 : Checked
    (route true [9, 6, 5, 0, 11, 2, 6, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f1727080b0e09271708270f08370b1f370b270a0d0e082f2f08372717090b09371f0a270e080c0b,
    0x01371f0a271727080b091f2f0b2f0a082f1f0827080c2f1f1f080b27]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1863 : Checked
    (route true [13, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271f08171f08170a090f0b170f080f090a]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos2112 : Checked
    (route true [5, 0, 4, 1, 3, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0a0e170f08270f0e0f080e0d0c0f0f0809170f080b1f080a27170f0909271f0b370b2f0e0f080a0e,
    0x010f0f0817170e1f0f0f080e0d0c0f1708090f081f0f08170f0827170b2f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos2116 : Checked
    (route true [8, 3, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x08080c081f2f1f1f080c080e17271f1f170f08080e0c08371717081f1717082f0b090c080e0d090c,
    0x011737081f171f171717]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos2449 : Checked
    (route true [2, 4, 6, 12, 3, 8, 2, 11, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x081f0a092f27090d2f2f092f08370a1f2727081f0a0e092f170a271f08090d0b2f27092f0a270d08,
    0x012f170a2f0e2727]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos2603 : Checked
    (route true [0, 2, 13, 4, 5, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01270f09170e1f0f09170e0b3f0d2f08]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos2684 : Checked
    (route true [4, 13, 5, 3, 8, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a1f0e082f172708092727080c272708270c0d270e271f2727080a370c2727080d09270e080b09,
    0x012f27082f2f2f080a1f1f080c1f370a0d270e2f2f1f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos2935 : Checked
    (route true [2, 11, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0d271708170a37272f0b2f080e2717080a0c0b3f1f270837080c270a2f1f27082f090c1f0a0b09,
    0x013f170f081727090e0c270f080a2f272f090c37]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos3050 : Checked
    (route true [0, 12, 10, 1, 4, 6, 5, 3, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x271f081f1f0a2727082f27080b090a0c2717082f1f081f1f08271f080b090a272f27270a0a090c0e,
    0x01272f270927080a]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos3149 : Checked
    (route true [2, 4, 7, 12, 3, 1, 11, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f1708170a0e08270f090f17080a271f0a0f17080a1f17091717080a0e080d0b2f0f090f0f080a09,
    0x010f37080f0f080a0f1708170a1f17092f0a080d1f0f0a0f0f080f0a]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos3243 : Checked
    (route true [0, 6, 4, 7, 5, 10, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f090f0f090a37170a2f270a092f3f090a0b3f370a270f090a09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3284 : Checked
    (route true [12, 2, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3425 : Checked
    (route true [2, 12, 3, 11, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3786 : Checked
    (route true [2, 1, 7, 10, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117172f0d27080d]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos3882 : Checked
    (route true [0, 1, 11, 3, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012737082f0d270a1f0a]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos3920 : Checked
    (route true [2, 6, 11, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x012f1717270d17370d1f080b0d2f0809]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos3990 : Checked
    (route true [11, 9, 10, 1, 0, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080f2f0f0a0f0a090f0f0f09270d090c0f0f270f0a0d0f0a090f0f270f0a0d0f0a090c080b1f0a09,
    0x010f0f0f0f092f0d0f0a090f0f0f092f0d0f0a090c0f0f270f0a0d0f0a090f0f270f0a0d0f0a090c]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos4200 : Checked
    (route true [4, 6, 5, 3, 8, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127271f0a1f0f080b2f0c092f0827272f0b0927080a270e]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5175 : Checked
    (route true [4, 10, 9, 1, 7, 11, 10, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0d27080c2f080f172f0d092f080f172f0d092f080c2f080b0d170a0937080d170a3f270d2f080d,
    0x01170f17172f0d270817]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos5251 : Checked
    (route true [10, 11, 9, 1, 7, 3, 4, 1, 9, 7, 3, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f173f172f0d0b3f172f0d0b0c2f080d170a0937080d170a3f27080d]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos5453 : Checked
    (route true [0, 5, 4, 9, 7, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0808270e0a0e0c0b271f080d2f0f17080a371f170f090a2f1f0f090a0e0c0b272737090c0d090a,
    0x011717091f1f1f090a0f1717080a17271f090a1f1717081f090a08170f081f270927]) (n := 100)
  decide +kernel

/-- 60 leaves below the indicated path. -/
theorem tilePos5537 : Checked
    (route true [4, 5, 3, 0, 1, 2, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0e0a0c0d0b271708170f08170e0b09170f0908170f0927090e1f1f0f090f0a0b17090f08170e0a,
    0x0f0f080f0e0a0c170f0a0f080f0f090e0f0f080f0e0a171727090b170f08090f08170f090e170f09,
    0x01170f09170a17080f0f080f0a170e0f0f090f0a1f0e0c0d0f0f082f0e0f0f080a1f0f09170e2708]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5903 : Checked
    (route true [8, 9, 11, 6, 5, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01172f1f082f0c09170e]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos5981 : Checked
    (route true [9, 4, 0, 5, 1, 9, 6, 10, 11, 13, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012f3f0e2f2f2f2f0c0e082f272f0c0e170b1f2f2f080d170b272708270c2f0b0e080d09]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos6030 : Checked
    (route true [10, 0, 1, 9, 4, 5, 10, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x012f1f370b091f2f091f370b2f0e092717080a0d]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos6312 : Checked
    (route true [9, 4, 13, 12, 3, 0, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x271f27081f0a092f0b0b27170a171f09270f080a1f1f0a0c0e272f1f082f0a0e0b27370a2f080d08,
    0x012f1f171f08092f270b0a271f0a0c2f370a270c0d09]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos6595 : Checked
    (route true [8, 7, 9, 11, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01271f1f270b090a]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos6663 : Checked
    (route true [13, 5, 4, 7, 10, 1, 9, 4, 6, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x09271f090b0c271f08171f080b271f0a2f1f17080a0b0c0d091f370a1f270927370a1f0e0b09080a,
    0x012f0f0827271f09271f08080a091f170b2f1f17080b0c271f3f0b090d2f0e17170a1717]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
