import SPR.N8.Atlas445.Pos013

/-!
# Kernel checks of 788 closed cells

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
theorem tilePos0064 : Checked
    (route true [12, 1, 0, 2, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos0872 : Checked
    (route true [10, 2, 1, 7, 11, 9, 7, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x010f1708170a2f1f0a1717092727080a080c271f1f0809370c0d]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos0928 : Checked
    (route true [0, 6, 11, 7, 9, 1, 5, 10, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f0f0a17170917091f0a0b270f0809]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1169 : Checked
    (route true [8, 11, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos1306 : Checked
    (route true [8, 9, 12, 6, 4, 8, 10, 11, 13, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f27080e270b271f08270e2f0b0c271708270b0d]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos1385 : Checked
    (route true [10, 2, 13, 11, 7, 12, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090f0f080e2f1f08170e0c171708091f17082717170808270a0b270e1f1708170e0c271f08090d08,
    0x010f1f08170e2709171f08170e2f090d2f09170f0f080b27]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos1539 : Checked
    (route true [6, 4, 12, 0, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171f0c0f08271f0a0d170e270f0f080817090f08170e093f270c0f08170e1f17080f0e090f080b]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos1542 : Checked
    (route true [2, 1, 10, 13, 4, 12, 0, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f08080f09170f080e2f170f0e082f09270f0f08080f090a0f0f08170e0f090e0c0d270f0e0f0e08,
    0x010f0f080f0f080e2f09270f0f08080f0f080a1709170f080e0c1f0f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos1854 : Checked
    (route true [8, 7, 10, 2, 12, 6, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f08171f080b0e170f081f0b0a1717081f0b172f1f0b091f2f0b0b0e371f0f081f17080b0e0a0c0d,
    0x01372f170a170b0e271f17080e270b270f0f080f0f080b0e0a0c170f0817]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos2166 : Checked
    (route true [4, 5, 0, 2, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080f0e0f0f0f080b170e090d0e170f08271f091f0a0e0a0b270f090f0a0f0f082f0e17082f0a0b09,
    0x1717091f0a0e1f0f080f0e0a2f0f17090f0b0f1709170a170b0d0e1717092f270f09090b17081f0f,
    0x01270f1f09270a0e]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos2196 : Checked
    (route true [4, 2, 6, 5, 10, 8, 11, 5, 0, 9, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e0f0f080f0c0f0f080e09170f080f0c0f0f080e1f1f081f0a0f0f080e090d0b0f0f0f090b0f0e08,
    0x011f0f0e0f0f080f0e091f0f080f0e170f080f0e090d270f080f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos2554 : Checked
    (route true [10, 0, 12, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f081f17080f08270a1f0f08170a0c0b0d27171708170a0b090f0f08081f0f090e170f090f0e0a0c,
    0x01170f081f0f08170a0b0f0f08092f0e1f081f0f090a1f1f0f080f0e1f0a0b27]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos2814 : Checked
    (route true [4, 6, 12, 3, 2, 8, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f1f1f09370e09271f08271f09370e090a270f080f0e170f0e170c270e0b0f0f0f090b170e0a08]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos3077 : Checked
    (route true [8, 4, 13, 5, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f081f0f080a2f17080c0e1f270a0d1f1f0f080a371f2f090a2f1f270a0a0c0e1f1f0f080a0d0b0a,
    0x01172f091f0b1f270a1f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos3131 : Checked
    (route true [2, 10, 1, 11, 6, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x091f2709271f0909081f0f0827170a090c170f0a171f0827081f0a09271f0a270a0c0817170a0e0d,
    0x01272f08270a370e1717092f0a270e0c27271708091f0e082f2f08171709]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos3218 : Checked
    (route true [12, 10, 2, 8, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0a17170a0f0f08090c]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos3269 : Checked
    (route true [9, 6, 5, 7, 1, 6, 11, 3, 7, 5, 5, 2, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x012f27172f0d0927080937082f27172f0d1f08090937080c27172f0d09370827172f0d092f080c0b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3432 : Checked
    (route true [12, 9, 12, 3, 11, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6,
      7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3608 : Checked
    (route true [13, 4, 7, 10, 2, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos3639 : Checked
    (route true [10, 4, 9, 1, 7, 10, 11, 1, 9, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f080d170a093f080f173f0d170a093f080b0c0d170a093f2f0a080d170a173f2f082f0d2f08090d,
    0x01170f170f173f2f080d170a093f080f173f0d170a093f080b0f173f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos4093 : Checked
    (route true [12, 7, 10, 1, 9, 4, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a171f0a2f1f09080b0927270a1f08273f0a1f270a171709080b090d17171f09090c0f17090e0a,
    0x012f2f1708091f2f090b0f270f08090c3f0e0f1f09171f090a270e171f09081f0f08170f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4109 : Checked
    (route true [2, 13, 4, 12, 7, 10, 1, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0a170f08170a271f09080b1f170a370a09270f082f0a1f1709270a1f1709080b2f370b3f0a090d,
    0x01170f08]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos4339 : Checked
    (route true [1, 9, 13, 11, 12, 0, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0a2f0f090f0f080a081f0f1f081f0b080b]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos4379 : Checked
    (route true [9, 13, 11, 5, 0, 8, 10, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f2f2f08270e092f1f1f08090b]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4505 : Checked
    (route true [7, 4, 7, 9, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f090f17092f172709090b0a1f1737090a1f172f0809170f0a0f0f0a0917170a1f170a090d0b0a09,
    0x010f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos4559 : Checked
    (route true [11, 7, 5, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0b0a272717080a092f27080d0837170b2f270937081f17080a2737080b2717081f08170b090e0a,
    0x012f2727080a1717080d2727080b272f081f0b2f0d092f2f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4836 : Checked
    (route true [0, 12, 3, 9, 8, 6, 11, 5, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f170927082717092f080a171f0a0d092f2f0a2f081f17092f083f0e270d1f1f092f082f0e0a090c,
    0x012727092f081f0d1717081f17081f080b270d0a]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5048 : Checked
    (route true [5, 10, 4, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f2f082f0d2f0809]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5150 : Checked
    (route true [0, 4, 3, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272f08270a09]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos5373 : Checked
    (route true [13, 5, 4, 0, 3, 8, 2, 4, 12, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080b27270a1f170a172f080b0809171f080f0f080a170f0a1f27081f0a080b0f17080f1f080b090a,
    0x01371f170a081f0f0a171f08270a0837270a3f2f0a080d0c37172f081f1f0e1f1f0a370e0d0c]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos5546 : Checked
    (route true [10, 7, 1, 2, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17090e170f08170e0a2f1709270f1708170a0b081f170a091717081f090e271f0817091f0e0a0c0d,
    0x010f17080f091717080a271727080b3f09170f0817090a0c1f170f0a0817090f0f08]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5694 : Checked
    (route true [9, 0, 1, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080a1f0b2f2f08090c0f0f0f080a170b27090f0f080f0f080f090a170f090b171717080a090c0d,
    0x010f0f0f080a1f090f0f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5966 : Checked
    (route true [13, 2, 1, 10, 4, 13, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x011f1708170b]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos6470 : Checked
    (route true [2, 4, 1, 12, 3, 7, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0f081f0a0e090d1f1f09270b170f09270b091f170a1f1f081f0b0e2f1f09171f08270a0e090d0b08,
    0x090b172f080f0f09091717090f0f09090b0d0f1f081f0a0f27081f0a09171f092f1f0a0e1f1f090f,
    0x01271f092727]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos6575 : Checked
    (route true [4, 12, 3, 1, 0, 2, 11, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1717091f17090b09080a2f1f0f08092f1708081f1f080b1f1f0b1f170808170f08170f080b090a0e,
    0x01172f08171709091f270927170a090e3f0b1717091717090b1717091f1f090b]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6968 : Checked
    (route true [12, 9, 1, 10, 7, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x080a09172708170f0f080a090b1f0f17080a171f081f17090a09171727080c27270f090a090b080c,
    0x010f0f0f080a17170a1f0f1f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
