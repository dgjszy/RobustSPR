import SPR.N8.Atlas445.Pos154

/-!
# Kernel checks of 761 closed cells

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

/-- 20 leaves below the indicated path. -/
theorem tilePos0503 : Checked
    (route true [6, 9, 4, 12, 0, 8, 10, 11, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01272f081f1f080a270e1727081717080a1f0e092f270927270a370b2f0e08272f1f09270b08090b]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos0683 : Checked
    (route true [9, 3, 4, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01372f2f09172f083f090e171f091f27092f090e372f27091f1f09270b0e080c0d2f1f090908]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0763 : Checked
    (route true [3, 7, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos0779 : Checked
    (route true [13, 5, 9, 3, 8, 4, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0b1f080c0b1f170b092f1f090d2f082f0a0e372f37090b270c270a271f27080b3f08370d1f0a090c,
    0x01372727091f0a2f0d373727]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos1477 : Checked
    (route true [6, 4, 5, 8, 3, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f371f1f090c1f2f1f0c092717081f0c0d0809270e]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos1508 : Checked
    (route true [7, 8, 3, 9, 13, 4, 5, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271f2f1f090c0d2f09]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos2338 : Checked
    (route true [0, 11, 5, 9, 5, 1, 5, 10, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01170f08]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2612 : Checked
    (route true [0, 2, 13, 4, 12, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f170f270d0f0a0c0d170e0f081f0f080f0e0f0f080f0e270f09170a3f0e0c0d17080b]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos2878 : Checked
    (route true [12, 3, 8, 9, 4, 0, 5, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17090a0c372f0a3f082727090a37270a2f1f0a171f08090b2f17082f0a083f2f17090b37080a0c0e,
    0x01271708170a2f271708271f0f0808090e27]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos2916 : Checked
    (route true [12, 3, 7, 2, 4, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a171f1708091f17080a0c0e27172f081f090e1f0a171f080f0a272f0b171f0809171f080a0e0c09,
    0x012f1f0927270927080c270a3727370b092f1708]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos2933 : Checked
    (route true [1, 12, 10, 7, 9, 4, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172708090a0c171f08270937270a2f090b27171f080b0f1708090a3f1f2f080927171f08090a0c0e,
    0x01171f082f0a3f091727081f090a1f27083709171f082f0a0f1f08090b171f082f0a]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos3358 : Checked
    (route true [2, 1, 7, 10, 11, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717092f0d3f270d0b1717092f0d171709270d0b0c27080d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3367 : Checked
    (route true [13, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos3550 : Checked
    (route true [5, 10, 11, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f3f2f0d2f081717090a2f0d370809]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3581 : Checked
    (route true [4, 2, 5, 7, 10, 8, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01270f27091f0a09]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3741 : Checked
    (route true [3, 4, 9, 1, 7, 10, 4, 1, 9, 1, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f172f0d2f08170a0937080f3f2f080937080b0c0d170a0937270a080d170a173f270d2f08090d,
    0x01170f170f172f0d2f08170a0937080f3f2f08093708]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos3974 : Checked
    (route true [11, 9, 1, 7, 10, 5, 9, 1, 0, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0d090c080f0f1f27080f0a0d090f0f1f27080f0a0d090c0f370f0a090f370f0a090c080b0f0a09,
    0x010f0f0f170f0a0f0a0d090f0f170f0a0f0a0d090c0f0f0f27090f0a0d090f0f0f2f090f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3989 : Checked
    (route true [8, 4, 9, 10, 1, 0, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos4091 : Checked
    (route true [0, 10, 1, 9, 4, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117271f0809271f0f082f0a090a172f17080a0d2f17080e]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos4108 : Checked
    (route true [6, 4, 12, 7, 10, 1, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f270f0809171f090a]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos4265 : Checked
    (route true [13, 11, 12, 8, 10, 0, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0b0a0b171f0a1f2727080a0b0d17170a37171f080a0c2f1f090b172f0a1f2727080a0b0d09080a,
    0x011737271f08090a171f0a270f1f090a0b2f370a271f27080a0b092f171f090a2f2f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4748 : Checked
    (route true [12, 3, 8, 9, 11, 0, 5, 10, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a1f270b0f17080a0e270f0a2f0f17080b171f080a0c171f081f0a270f1708091f2f080a0c0e08,
    0x010f1708]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos4756 : Checked
    (route true [3, 8, 9, 4, 0, 12, 10, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f080a0c1f27081717080a0e0f0f081f09171f080a1717091717080a0c1f2709171f080a0e080d,
    0x010f17081f0a0f0f08170a0e1f17090f17080a1717081f0a0e080f17081f0a171f08]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos5335 : Checked
    (route true [10, 9, 1, 7, 4, 3, 9, 1, 7, 3, 11, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f172f0d0b0d2f08170a092f080d170a3f0d170f173f172f0d0b0d2f08170a092f080d170a3f0d0c,
    0x01170f17]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos5370 : Checked
    (route true [11, 5, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f37081f1f08090c271f0827170a272f0a0b1f0f0a1f1f0a0b3f0d081f1708271f080a090c0a]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos5480 : Checked
    (route true [11, 3, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f27080f09270f17080f0f080a3f1f0a0f0f0a0b0d0c17090a]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos5780 : Checked
    (route true [7, 3, 8, 6, 2, 4, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f09090f17090b080f1f082f090c1717090f0f09093f170f090b1f270b09080f17081f090c0a0d,
    0x010f17090f0f090f0f0909080f0f090c1717090f0f090f0f0909080f0f090c0a0f0f09170b0f0f09]) (n := 100)
  decide +kernel

/-- 50 leaves below the indicated path. -/
theorem tilePos5808 : Checked
    (route true [3, 8, 6, 2, 4, 12, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170908090f0f080f0f08090c0f0f080f0f08170a0b0f17081f0f0908090f0f080f0f08090c0a0d08,
    0x0f0f090c0a0d0f0f080f0f08091717080c1f17081f0f09090f17090c0a0f0f080f0f080b0f0f0817,
    0x010f17091f17090a0f1f080f1f08090f17082f09]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos6038 : Checked
    (route true [0, 10, 1, 9, 11, 5, 10, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x011f270b27081f0a272717080b2708270a372f0b1f0f08081f2f1708090e3f0a0d0c]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos6123 : Checked
    (route true [9, 1, 4, 10, 13, 12, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x011717080f270917170f0f08080f0f080c091f0b080e]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos6324 : Checked
    (route true [0, 2, 4, 1, 12, 3, 7, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0d092f270a372f0a0e2f1f0b272f082f0a1f1708270a0c0e09172f091f2f082f1f08270a0e090d0b,
    0x011f2f081727092f0a2717082f0a2f0c0e1f2f082f0a]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos6662 : Checked
    (route true [6, 5, 4, 7, 10, 1, 9, 4, 6, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01172f0f080a]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos6686 : Checked
    (route true [3, 7, 1, 9, 4, 13, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f172f2f1f1f2f080e37090d080c0d]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos6699 : Checked
    (route true [11, 2, 5, 10, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x013f1f0a27170f0a1f0a2f270a0817170a0d0c090f2709170a3f27270a2f0a0c090e]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos6760 : Checked
    (route true [9, 3, 1, 7, 4, 6, 5, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x17081717080a091717082f0a2f271f090b09081f17082f37090b0e1f17082f1f08092f1f080e0c0d,
    0x010f0f0a0f0f0a090f170a0f170a0908171708171708090e1f17081f1708090c371f27090b17]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos6835 : Checked
    (route true [5, 3, 1, 7, 2, 4, 6, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x09171709171708171f08090b080a2f170f08092f271f080b0a0e2f1717080927170f08092f0e0a0c,
    0x011f2f091f27080b1f1f0b2f270b0908171717080b173f0b]) (n := 100)
  decide +kernel

/-- 51 leaves below the indicated path. -/
theorem tilePos6861 : Checked
    (route true [4, 6, 5, 3, 0, 2, 11, 13, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f0a0f0f08170a090f1f09270f080e0f0f0a1f0f0a0e090d0b170f081f0a170f0a1f170a0e0b080a,
    0x1f0f0a0e090d271f0f0f080e090b170f0a170f0a0e1717081f1f080e0b08170f0a1717082f0a0917,
    0x010f0f0a1717080f0f080e091f0f08170f080e37170a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
