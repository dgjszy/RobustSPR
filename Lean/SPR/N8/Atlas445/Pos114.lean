import SPR.N8.Atlas445.Pos108

/-!
# Kernel checks of 702 closed cells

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
theorem tilePos0069 : Checked
    (route true [2, 11, 5, 1, 0, 9, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3,
      1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0230 : Checked
    (route true [7, 1, 9, 5, 1, 11, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos0424 : Checked
    (route true [8, 7, 3, 13, 9, 4, 5, 8, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f0b2727081f0b372f080e0c1f1f082f0b2f2f082f0e0c0d2f2f0b1f17081f1f080b272f0b0d0c0a,
    0x01271f2f0809]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos0449 : Checked
    (route true [5, 4, 3, 0, 2, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x013f271727080c2f370b2f0c0e1727081f171f080b0e0a370908]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1311 : Checked
    (route true [1, 2, 13, 11, 5, 0, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011717081717080d171f08170a170e0c17091f0f0908271f0817080b]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos1379 : Checked
    (route true [4, 7, 12, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f081f092717080d170c1f0e08272717090809271f091f1709170e081f0c1f1f08090a0b1f17090e,
    0x012f1f1f0808171f08091f1f083f091f0c0a2f1f090f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1551 : Checked
    (route true [6, 11, 12, 0, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01170f0817092f170f090d0f090a2f0e0f080f0f080f09170e0f080b]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos1731 : Checked
    (route true [3, 7, 2, 11, 6, 5, 10, 8, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9,
      1]) := by
  apply checked (s := stream [
    0x08270a0c0e09271f170a091f170a2f080c1f1f0a1f081f0c0e172708270a2f2f081f1f090c0e090d,
    0x012f3727270a0c09170f0827081f0f080c0e2f0f17080f0a270b0c1717082f0b171f]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos1891 : Checked
    (route true [8, 6, 10, 5, 7, 11, 5, 9, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f17081f082708]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2351 : Checked
    (route true [11, 0, 8, 5, 10, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127272f080f0b0d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos2425 : Checked
    (route true [6, 8, 2, 11, 6, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2426 : Checked
    (route true [5, 3, 13, 8, 2, 11, 6, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01373f0a2708]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos2580 : Checked
    (route true [10, 1, 7, 9, 13, 11, 3, 5, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01172708270a272f090e171f0837092717090a2727080e0c1f1f082f0a2727081f1f080a270e0c0d]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos2697 : Checked
    (route true [5, 10, 8, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d2f0e0b091f170a2f2717080a0b1f270a0d270e080a27172f0a1727092f082f0c1f0e0a090c2f0e,
    0x01171f1f1f0827080a2f0e091f270a1f1f082f0a27370a2717170a090c2f2f09]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos2812 : Checked
    (route true [7, 11, 6, 5, 3, 2, 8, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x090e090b271f08172f082f0e091f1f0827270a0927271f09090e37171f08091f171f08090e0d0b0a,
    0x013f1f2f082f0e092f27081727081f27]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos2909 : Checked
    (route true [10, 8, 9, 4, 7, 5, 10, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f090f17080a1f27082f0a1f2708270a0e081f170a2f091f1708270a080d]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos3209 : Checked
    (route true [11, 10, 5, 5, 9, 1, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x091f172f0d090c0b092f172f0d172f0d0c1f17270d091f172f0d090c0b090a2f080d092f2709080e,
    0x012f372f092f08172f172f0d172f0d0c1f172f0d]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3631 : Checked
    (route true [0, 3, 11, 1, 9, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f0809]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3690 : Checked
    (route true [12, 3, 4, 9, 1, 7, 10, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f080b0f173f0d2f08170a0937080f173f3f0c2f080d170a093f080b0c0d170a093f0f0a080d170a,
    0x01170f170f173f0d2f08170a0937080f173f3f0c2f080d170a09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3706 : Checked
    (route true [2, 12, 10, 4, 9, 1, 7, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos3893 : Checked
    (route true [3, 5, 9, 12, 9, 7, 1, 4, 10, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27080b0c2f080d170a093f080f17172f0d172f0d27080b172f0d0f3f090b0c2f080d170a3708090c,
    0x010f17172f0d172f0d27080b172f0d172f0d]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4368 : Checked
    (route true [12, 11, 0, 8, 3, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117172f0808271f0927171f090a1f0e080d171f270f090a08091f270e1f090b3717270809170e0e]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4601 : Checked
    (route true [2, 11, 7, 12, 10, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f1f0a37170a0b092727092727080a271f082f2f082727090e0c2f1f090a0b271f0a37170a0b0908,
    0x011f2708270a372f091f1f090a0b]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos4746 : Checked
    (route true [1, 9, 11, 0, 5, 10, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f170a1f1f08370a083f1f0a2f270a1f27080a080b]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos5024 : Checked
    (route true [0, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f37082f0a2f2f080b270a0909]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5080 : Checked
    (route true [0, 11, 10, 1, 9, 1, 7, 3, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f0809]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos5399 : Checked
    (route true [11, 5, 5, 3, 1, 7, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01372f092f082f27080b370827270927082f1f080b3f080a]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos5659 : Checked
    (route true [11, 6, 5, 10, 8, 9, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f0a170f0f0808170b090f0f0a0f0f0a0b170f0a090f0f080f0f080a080a]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos6021 : Checked
    (route true [2, 5, 4, 3, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x012f3f082f2f0b270b2727082f2727080b270a0e1f2f272f08080e0b0809]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos6131 : Checked
    (route true [1, 0, 2, 11, 5, 10, 7, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x080a0f27080f27080a17170a2f0b0e0c1f270a1f370a0e0f17091717090a1f1f0a2f0b0e0c0d2f0b,
    0x013f0f17]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos6211 : Checked
    (route true [10, 0, 11, 9, 5, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x172f0937271f0a0b091727092f0a0e1f1f170a090c171f09270c2f0e0a0f2709170c270e2f0a0d09,
    0x011727081f0a]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6389 : Checked
    (route true [10, 8, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x080a17170a0e17172f09091708171f1f0a090a2f0e0c272f0a1708171f1f0a090a2f2f0a0c170e0d,
    0x012727271f0a0b091f0f1f090b27]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6410 : Checked
    (route true [3, 6, 1, 9, 4, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0c09271f17081f17080e1717081708270e0d3f1f1708270e0d0b1f17080c1f270b2f08170c0d0908,
    0x012f1727091f0b1f270b0d27]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos6451 : Checked
    (route true [4, 13, 5, 10, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x080a1f1f0a0c2727270a09270c0d0e0b08092f27081f2f08371f0a0b27170a1727091f0a0b08090a,
    0x012f2f08172f09172709171f090a0b1f1f083f0a3f2f0a0f2f091f0f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos6473 : Checked
    (route true [8, 12, 3, 7, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f0b2f1f0a370b2f170a172f0a0b080a17272f0a1727080b0937272f0b2f27082f170b0b08090a0c,
    0x011717170827270b0e09]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6509 : Checked
    (route true [4, 13, 12, 10, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x080b172f08172f090b0f1f091f1f0a0b08172709272f0a0b1f170a1f17082717080a0b080d0e090a,
    0x01172f37271717080b0e0a092f2f081717082f1f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
