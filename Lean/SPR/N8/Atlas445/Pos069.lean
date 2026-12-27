import SPR.N8.Atlas445.Pos063

/-!
# Kernel checks of 768 closed cells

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

/-- 12 leaves below the indicated path. -/
theorem tilePos0769 : Checked
    (route true [11, 9, 8, 5, 10, 7, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0127171f0827080f17080f080a0f0b0d171f08170a270b08]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos0913 : Checked
    (route true [8, 7, 4, 9, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1f0c0d0b2f370a2f0c2f0f0f090a0f0f091717090a081f3f0a0c271f0a2717170a0908170c0d0b0a,
    0x01272f081f27080a37270a17170917170909081f27090c1f3709171f093f0b08]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos1113 : Checked
    (route true [9, 4, 5, 1, 0, 2, 5, 0, 1, 11, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1,
      0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1129 : Checked
    (route true [12, 0, 4, 2, 1, 5, 0, 4, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5,
      4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1250 : Checked
    (route true [2, 3, 11, 13, 12, 7, 2, 1, 10, 4, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f3f0b2f1f1f09082727080c1727090e1f2708170e0d081f3f0809]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos1256 : Checked
    (route true [8, 10, 4, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e093f271f0a2f172709083f0d2f0c1f271f080b170c1f0d082f0e0b090a1f0f2f090a0d270c170e,
    0x0117272727081f080b17]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos1622 : Checked
    (route true [12, 8, 7, 10, 13, 2, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f1f0b0e0f0f08170f080b170f0f080b0e0a2f3f370b091f17080e2f170f17080b091f17080e0a0c,
    0x01170f081f0b]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1694 : Checked
    (route true [12, 6, 3, 8, 11, 0, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x08080e2f0b092717081f0e1f27083f0e1f1f081f0e0d2f0f08170c270e082f2f0c17170e080b090c,
    0x012f2f270e270b0e171f082f2708170f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1879 : Checked
    (route true [13, 10, 7, 9, 5, 1, 6, 5, 10, 7, 4, 5, 9, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos2394 : Checked
    (route true [11, 10, 0, 12, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f0f090a2727090f090b0d0f0f0917090e0c0f0f0f080f0e0d0f0e0a17080b0f0f08090f0f0808,
    0x2f0f090a1f17092f0f090a0c17081f0f090a170f09270a27370f090a0d17170a17090e1f170a0f09,
    0x01171709]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2515 : Checked
    (route true [9, 13, 11, 7, 12, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f091f172708092f0c2f0e081f1709271f09172f080b0809]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos2719 : Checked
    (route true [2, 11, 0, 12, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170c170a17080e270f090f0a3727090f08270a1f0f080f0a0c0e0d0b17170e1f1f080f0a17080b09,
    0x011f0f091f0e17083f1709270f080f0a0e0d2f0f090f0a170f0e]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos2850 : Checked
    (route true [12, 3, 11, 1, 9, 0, 12, 10, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08091f2f1f09080f1f08090c172f090f0f0809270f09170e0f0817090a1717090f0f08090c0f0808,
    0x010f27082f170927170e1f090a080f2f]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos3109 : Checked
    (route true [0, 5, 3, 9, 1, 11, 13, 2, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f09170f080a2f27081f0a091f0f081f37090b1f27090a3f1f0f082f0d0b2717080a090c]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3561 : Checked
    (route true [2, 1, 7, 10, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717370d27080d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3708 : Checked
    (route true [2, 1, 7, 5, 9, 12, 10, 4, 9, 1, 7, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6,
      7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3807 : Checked
    (route true [7, 5, 9, 12, 3, 11, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080d170a093f080b0f173f3f0c2f080d170a093f080f173f3f0c2f080d170a093f080b0c0d170a09,
    0x010f170f173f3f0c2f080d170a093f080f173f3f0c2f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4046 : Checked
    (route true [8, 9, 7, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos4312 : Checked
    (route true [5, 7, 3, 1, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x092717090b0f0f081f0a0f0f08170a0b2f170a090a271f091f27080b2f17081f1708091f0e0a0e0c,
    0x01172708170b1f090f0f081f0b17090a27170b27091f0f0a1f090a0e1f0f1708081717080a171f08]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4336 : Checked
    (route true [10, 8, 9, 13, 4, 12, 0, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f27090c1f27080f17080a171708270a0c081f1f081717080a3f0e1f1f08370a2f2f080c2f0e080d,
    0x0127170a]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos4340 : Checked
    (route true [8, 9, 13, 11, 12, 0, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17080a1717080e0c080d272f1f0f09270e0a0827170b2f1f0a1f0b371f0a270b1f2f090e0c080d0b,
    0x01170f090f0f080a0f0f08170a171f08370a0c0827170a171708270a0c1f1f091717080a1717090f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos4694 : Checked
    (route true [12, 3, 13, 9, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127170b1f171708270b081f271f0f090a08092727090b270f27081f0b090c0e]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4797 : Checked
    (route true [1, 2, 11, 0, 5, 8, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0a170f0a2f170a0e08272f0a1f370a080d2f370a2f0f0917170a27370a0e0c271f1f080a0d080b,
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4963 : Checked
    (route true [12, 1, 6, 7, 5, 4, 3, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5139 : Checked
    (route true [8, 7, 4, 10, 1, 9, 7, 1, 3, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5169 : Checked
    (route true [11, 10, 9, 1, 7, 4, 10, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f092f080c2f080f172f0d092f080f172f0d092f080c2f080b0d170a093f080d170a3f270d2f080d,
    0x01170f170f3f092f080f]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos5676 : Checked
    (route true [6, 2, 5, 10, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x37090c0d3f17090a090b270f27170f08090b0d1f0a08271727091f0a3f27092f0a092f0f08080b0c,
    0x011f2f092f0f08170f080c2f0f081f0a1f0f081f0a0c0d172f090a1717081709171f081709272708]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos5699 : Checked
    (route true [4, 5, 3, 0, 8, 2, 4, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f08172f08091f27080e171708171708091f1f080e0a]) (n := 100)
  decide +kernel

/-- 55 leaves below the indicated path. -/
theorem tilePos5726 : Checked
    (route true [8, 2, 4, 12, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08092727090a0f0f080f0f08091f1f080e1717090c0f0f080f0f08092f1f080e1717090c0a0d0b08,
    0x0f0f0809170f080e0f0f080f0f0809271f080e0a170f09170f090a0c0d0b1717091717080a270f0f,
    0x010f0f091717080a371f091717090a0d0f0f083f09170f083f090a0f0f08]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos5946 : Checked
    (route true [11, 12, 7, 10, 1, 2, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x011f2f1709082f0b1f170b27090a370b3f270b1f27080a1f2f080b0e]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6153 : Checked
    (route true [10, 1, 11, 6, 9, 5, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a081f2f1708270a090d2f1f082f0a27080c173709170c0d2717082f0c1f0d0a172f091f0a081f0e,
    0x011727092f27170a0b092f170827]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6186 : Checked
    (route true [9, 3, 7, 4, 13, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x090b1717091f17090b0a082f1f2f09090c1f2f082f270a092f1f370b09273f090a08172f080c0d09,
    0x01172f270a091f0c273f091f27090a171f092f2f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos6268 : Checked
    (route true [2, 1, 3, 0, 4, 5, 3, 9, 1, 7, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01271f08272f09270a0c]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos6379 : Checked
    (route true [6, 11, 12, 7, 3, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f0f08271f0809170e1f17082f27090b270e0a]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6583 : Checked
    (route true [11, 12, 3, 8, 0, 2, 11, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f2f0a09170b0f17091f0b1f171709091f1f090b080a1f1f0f08091f0b171709270b1f270b080a0e,
    0x011f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6942 : Checked
    (route true [8, 10, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0117371f080a171f1708370a3f1f0a271f0a08170f081f0a0c0d090a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
