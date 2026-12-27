import SPR.N8.Atlas445.Pos086

/-!
# Kernel checks of 731 closed cells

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
theorem tilePos0005 : Checked
    (route true [2, 5, 1, 0, 11, 2, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0258 : Checked
    (route true [8, 5, 0, 1, 1, 0, 5, 1, 2, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos0420 : Checked
    (route true [2, 4, 5, 8, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01272f0b1f08270e27370b2f1f1f080b09272709270a1f080e0b]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos0492 : Checked
    (route true [8, 10, 13, 11, 9, 0, 12, 8, 10, 4, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0e081f3f0b2f0c17171f080b270c2f0e080d1f370b171f0b270c2f0e082f2709272f081f0e080d0a,
    0x01371f17090b371727081f0c0b1f2708]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos0523 : Checked
    (route true [11, 9, 10, 13, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f37371f0b170a370b081f27170b080d0c0f090f0b1f0a]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos0721 : Checked
    (route true [1, 10, 11, 0, 12, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f1f082f0b1717080f0b1f2f080f2f080b0f170817093f0f090b0d080c1f170b17170b080a]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos0732 : Checked
    (route true [0, 9, 10, 8, 6, 5, 4, 9, 10, 13, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f170b080b0f17081f0b0a170f0a270b0927270b1f0f1f080b271f090a08172708172f080b090c0d,
    0x012f270b1f170b0b2f170b0a0f1708170b09271f1709081727080a2f2f170908090c1f1f1f0b0817]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos1032 : Checked
    (route true [1, 12, 4, 7, 2, 1, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1f1f2727090a0b091717090c0d0f082727170a172f09170b270c0937270b2f0a1f0c0d0b0f080a0b,
    0x011f27091717091f171f090a1f1f270b0a090b1f2f0f08171f090a0b]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1033 : Checked
    (route true [8, 12, 4, 7, 2, 1, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012f0f08271f270909171f0a1f1f2f0a0b090d17081f2f0f08090a0b]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos1297 : Checked
    (route true [2, 6, 12, 10, 8, 4, 13, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b0a090e2f2f091f2f2f09090e0d371f0b2f17081f1708170c270a0b0e273f0e0d08172f091f0e0c,
    0x01271708270b3f170b09172f1f080b1f27082f27090b1f27]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos1323 : Checked
    (route true [3, 2, 13, 11, 5, 7, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f1717080e27090f17081709272f081717090d0e0c083f09]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos1832 : Checked
    (route true [12, 6, 4, 8, 10, 0, 12, 4, 9, 1, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0a09171708170f0817170a17080c0e2f0f0f080e090d170f0e081f2f080f17080f0f0e08090b0a,
    0x011717082f170f08170f080e0817170f08080b090f0f0817170817080e27]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos1839 : Checked
    (route true [1, 7, 10, 2, 5, 6, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0137270b270b1f0a172708172f0827091f1727081709080b0e272f1f092f1f0b0b0e0d271f0b0a0c]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1930 : Checked
    (route true [10, 2, 13, 11, 12, 0, 8, 2, 10, 4, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e082727091f0c2727091f0e2f0c080d1f17093f1f091717080e08271f09271f091f0e2f0c080d09,
    0x011f1709270e2f171f080b2f0c171f08]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos1954 : Checked
    (route true [11, 12, 0, 8, 2, 10, 11, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f1709272f1f0e0c2f0b080f0f08170b090a370b27271f0908171f082f1f0908270e0a271f090b0e,
    0x011f1f273f170b0c0d270908]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos2003 : Checked
    (route true [8, 6, 10, 5, 2, 4, 0, 8, 12, 10, 11, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x08171f080b0a080c372f1f093f0b081f1f2708080a371f0b37270b37171f08090e27270b0a080c0d,
    0x012737170b270a1f0b083f170b373f1f09082f0b1727]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2053 : Checked
    (route true [1, 0, 3, 9, 13, 11, 5, 7, 2, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012717091709]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos2610 : Checked
    (route true [9, 13, 11, 5, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2708170f0f082f0e0c2f081f17080b2f0d09]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2715 : Checked
    (route true [13, 0, 3, 12, 8, 9, 11, 7, 5, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f2708082f271f0a080b172f0809271f270b17090e0a1f2f0837092f1f090a0c]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos2780 : Checked
    (route true [13, 12, 10, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08270a27170a17270908170f093f0a270f08270a080d0b171f090c090f1709270a171f092f0a090a,
    0x01171f09171f092f0f080a0b270c170f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos3514 : Checked
    (route true [10, 4, 9, 1, 7, 10, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d170a2f080937080f173f0d2f08170a0937080b0c0d170a093f0f0a080d170a173f270d2f08090d,
    0x01170f170f17370d170a2f080937080f173f0d2f08170a0937080b0f1737]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3623 : Checked
    (route true [0, 10, 4, 1, 9, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f08270a09]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3776 : Checked
    (route true [0, 5, 9, 12, 3, 11, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f270a]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3915 : Checked
    (route true [2, 7, 1, 10, 1, 9, 4, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117171f0d0d]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos3981 : Checked
    (route true [10, 7, 5, 5, 2, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272717173f0d092708091f1f0908171f091f0827170f270917080d092708090c0e]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3991 : Checked
    (route true [8, 0, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4291 : Checked
    (route true [5, 0, 3, 8, 2, 4, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x082f2708271f0808370e0b091f1f080c271f082f08171708372f08270e0b091f1f080c0a2f1f080e,
    0x013f3708271f]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos4503 : Checked
    (route true [1, 0, 4, 7, 9, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170f0a2f1f09090e170f0a17170a091f170a271f0a09080f0f1709090c17170a2f1f0a090e0d0b0a,
    0x01170f17090a2f171f08090b171f08170f0a09171709170f0909170f0a0f0f0a09081f0f1708090c]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4755 : Checked
    (route true [1, 9, 4, 0, 12, 10, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f08170a1f0f090f17080a080f0f0a0f1f082f0a080f1f082f0a0f27081f0a1f2f08370a0e080d0b,
    0x010f]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4778 : Checked
    (route true [5, 8, 10, 4, 0, 5, 8, 3, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f1f0827090a271f1f17080a090c271f2f0a092f0c0e2f3f37091f17080c0a1f3f0a0e08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5156 : Checked
    (route true [8, 7, 4, 3, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6077 : Checked
    (route true [11, 5, 7, 10, 1, 2, 4, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x1717081f092727081f27080908371f1709270b080b0a373709373f090b2f27082f171f09080b0a0e,
    0x011f27083f091f1f0b271f0909082f0f1f08090b]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos6183 : Checked
    (route true [3, 0, 4, 13, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x090a081f2f270a090c2f271f1f080b09272f0b0a1727091f0a082717080c0d0e172f3f0b270a0e0a,
    0x012717082f0b1f0a1737092717082f2709090b1717091f1f090b0a271727090b1f2f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos6360 : Checked
    (route true [6, 11, 5, 0, 3, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0127370a]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos6702 : Checked
    (route true [8, 6, 4, 2, 12, 10, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f37270a0b17172f090b0a]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6836 : Checked
    (route true [12, 3, 1, 7, 2, 4, 6, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x090f0f080b080f0f091f1708091f1f081f270809080a1f37092f2f090a0e1f0f0f08092737090a0c,
    0x010f0f09170b0f0f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
