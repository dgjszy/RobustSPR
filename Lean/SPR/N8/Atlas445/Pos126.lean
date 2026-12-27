import SPR.N8.Atlas445.Pos120

/-!
# Kernel checks of 802 closed cells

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
theorem tilePos0110 : Checked
    (route true [2, 4, 5, 1, 0, 9, 4, 5, 0, 1, 9, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos0305 : Checked
    (route true [5, 7, 9, 1, 3, 5, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0117171f0808170e17091f0f090f0e0c]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos0373 : Checked
    (route true [5, 0, 3, 11, 13, 9, 12, 8, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x171f092717082f0c27080b0c1727171708090b1f08170f080c0e2727091727090c171709170c0e0a,
    0x01272f0b1f082f1f0827080b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0535 : Checked
    (route true [0, 6, 12, 4, 3, 2, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0550 : Checked
    (route true [4, 13, 5, 7, 9, 1, 3, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x2f1f0b1f0a170c370e0f0f08270b0f0c270e1717080f0e0a0d08170f08090f0f1f08170e0817090b,
    0x01271709]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos1042 : Checked
    (route true [1, 9, 12, 11, 7, 2, 1, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1f2f09090c2f1f0b0d0b0a0f08171f0a1717370a1f1f0b0c17170a2f0c0d0b0a0f08090d0c0b0f08,
    0x1717270a0a271f2f17270a090a0b0f0f09172f17270f0b0a0b0b0a090f0f2f090b17171717090a27,
    0x01271f09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1147 : Checked
    (route true [7, 4, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1511 : Checked
    (route true [4, 12, 8, 0, 10, 9, 13, 4, 5, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x08083709372f1f1f080c2f0e08172708090b2f272708081f1f2f080827090b0a1717082f091f0e0e,
    0x0127272f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos1690 : Checked
    (route true [5, 2, 10, 1, 11, 0, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f27081f27080a27092f37081f09272f0817090a0c270f0908]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos1789 : Checked
    (route true [2, 6, 12, 0, 11, 2, 6, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011717081f270b09171f090f080c171f0b170f0b092f170a2f170a09172f0b080c0b]) (n := 100)
  decide +kernel

/-- 63 leaves below the indicated path. -/
theorem tilePos2378 : Checked
    (route true [3, 0, 9, 1, 4, 0, 10, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f09090c0b0d0f0f0f0f09090f0f0f09090c0f1f0f08090f1f0f08090c0b0d081f0a09270a090c,
    0x1f0f08090f1f0f08090c0b0d081f0a09270a090d170f0f0f0f0f09090f0f0f09090c0f0f0f09090f,
    0x090f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0b0d0f0f1f0f08090f0f0f09090c0f,
    0x010f2f080f0f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos2524 : Checked
    (route true [0, 9, 13, 4, 0, 3, 5, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01270f090f0e3f0d1708]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos2815 : Checked
    (route true [0, 11, 6, 12, 3, 2, 8, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x170f08170c0f080e0d0b170f080f0e171709170e0d270f0e0f0f080e170f0e0f080f0f090e0d0b0a,
    0x1f080f080f0f090e171708370c1708170f08170c0e0d1717080f08270f0e0e170f081f2f080f080c,
    0x012f]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos2875 : Checked
    (route true [2, 4, 0, 5, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2717081f0a0e2f27091f0a0b270f081f0b09]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos3223 : Checked
    (route true [11, 5, 5, 3, 9, 8, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b2f08092f27092f3f2f0b2f080e0c2f082f27092708092f2708271f08090b0a372f27090a3f0908,
    0x012727092f1f082f090c2f082f27080b27270927]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos3265 : Checked
    (route true [8, 6, 4, 3, 7, 5, 5, 2, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012727092f08271f080b172f1f08090a271f0908]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3904 : Checked
    (route true [13, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3932 : Checked
    (route true [8, 10, 1, 9, 6, 11, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos4205 : Checked
    (route true [7, 2, 11, 13, 5, 3, 8, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127270a270d1f2f090b2f1f092f272f09270c0e0d3f270a0b09]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4319 : Checked
    (route true [8, 3, 2, 13, 4, 5, 0, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717081f0a1f1f090c2f0e1f1f08370a2727080c2f0e08271f08370a1f0e2f270a2f0c080d]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos4598 : Checked
    (route true [10, 1, 0, 9, 4, 7, 12, 10, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f081f27080a1f1f092f1f080a0e1f17081f17080a0d]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4701 : Checked
    (route true [1, 2, 4, 0, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f08083f0a272708170a2f1f091f0a080c0d1f270f09081f0a171f08170a272717090e270a080c0b,
    0x01171f0f09082f0a0f1708170a3f171f080e270a080c17170827]) (n := 100)
  decide +kernel

/-- 57 leaves below the indicated path. -/
theorem tilePos4774 : Checked
    (route true [12, 10, 13, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x081f0a0f17080f0f080a0b090e171f08270b0f0f08170a170f0f0808170a0b0f0f0b170a090e0a0c,
    0x0a37170a0b372f09171f080a0f0f0a0f0f08170a080f17081f0a17170827091f0f090a080d0b0f0f,
    0x010f0f0a2f0f0a0f0f08170a0b170f0a090e0f17080f0f08170a0f0f08090e0a170f]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos4828 : Checked
    (route true [5, 3, 9, 1, 6, 11, 5, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f27170827091f17091f1f090a0c2f0d0e2f08]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4865 : Checked
    (route true [8, 3, 6, 11, 5, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2727090a080f27092f271f1f080b0a090c2f2f27090a2f0d172f091f271f080a1f0d090c083f0d0a,
    0x0127172f0a17171f080a091f1f090d27]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4957 : Checked
    (route true [10, 5, 7, 2, 5, 1, 6, 7, 5, 4, 3, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d172f0d0a0d092f08092f08371f082f1717270d172f0d0b17270d172f0d0b0a0d092f08092f080c,
    0x01271f082f17172f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5185 : Checked
    (route true [2, 1, 7, 4, 10, 9, 1, 7, 3, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717092f0d27080d]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5265 : Checked
    (route true [0, 10, 11, 1, 9, 7, 3, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f2f081f0a09270a]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos5444 : Checked
    (route true [11, 9, 12, 0, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1717171f08080a0f0f0a090c]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos5679 : Checked
    (route true [4, 6, 9, 5, 10, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e1727090c171f080f1708092f17080c2717080e0a0d090b273f17171708092f17080a1f080d0b08,
    0x0127171f091f0a092f1f17081f17080a091f2f092f17080a1f0f0f0809370f0f08090b171f09]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos5707 : Checked
    (route true [1, 10, 9, 4, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x081f0917170a0f0f08092717080e0a0d1717090f0f081f090a1717083709272f08171708090a0d08,
    0x01170f09170f081f090a170f]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos6221 : Checked
    (route true [2, 1, 3, 0, 11, 9, 12, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x3f2f0b1f1f090a272f0b1f2f090a0e171709171f090b272f090a2f27170a09171f09082f0e0e0c0d,
    0x0117170b1717090a1f1f09171f090a0e0f0f091727080b2f2f0b0a3f170f080b2f1f0f080b0a0e0c]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6557 : Checked
    (route true [2, 13, 11, 12, 3, 1, 0, 2, 11, 5, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f1f2709093f0b1f2f0937270b0b2f2f09271f0a0c371f1f0a090d272f2f090d0b0908]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6580 : Checked
    (route true [11, 12, 10, 1, 0, 2, 11, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1717090b09081f0f0f090b0f0f092717090b080a0f0f091f1f090b171f0908170f081f17090b0a0e,
    0x010f0f091f17090b1f171f090b3f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6629 : Checked
    (route true [6, 10, 12, 0, 2, 4, 13, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x170a2f17080e27270a092f2f090d0b1f270a083f270a271f0a1f170a09271f0a0d0b1f170a080a0c,
    0x012f2f0f080b272f090a17270917170a093f0d17]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos6810 : Checked
    (route true [8, 7, 11, 5, 9, 1, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0a0f0f091f2f080b080c0d0b1f170a0f0f0a0f0f080f0f080a0c1f170a17170a27270a080c0d0b0a,
    0x01171f08270a1f1f0b0f17092f2f0b080c0f0f090f17080a2f17]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
