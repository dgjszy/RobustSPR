import SPR.N8.Atlas445.Route

/-!
# Kernel checks of 701 closed cells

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
theorem tilePos0139 : Checked
    (route true [7, 11, 2, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 59 leaves below the indicated path. -/
theorem tilePos0249 : Checked
    (route true [2, 4, 5, 0, 1, 9, 4, 5, 0, 1, 5, 0, 1, 1, 0, 5, 1, 2, 11, 3, 1, 0, 5, 4, 3, 2,
      1]) := by
  apply checked (s := stream [
    0x0f0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0c0d0908,
    0x0f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0f0f0f0f0f09090f0f0f09090a0f0f0f09090f,
    0x010f0f0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080f0f0f0f0f0909]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos0681 : Checked
    (route true [12, 0, 8, 2, 3, 4, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x2727270b0817271f0908091f17090b0e372f2709171f0809082f0b171708171708092727090b0e0c,
    0x011f1f171f081f09270b0e08170b]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos0782 : Checked
    (route true [5, 1, 11, 6, 12, 9, 3, 8, 4, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0b270e17092727081f2f0b081717080a37093f0e0c1f1f0f08270d170a0c0f08170e083f170e0a0b,
    0x011f27081f0a1f091f0e1f170f090c083f0a1f1f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos0789 : Checked
    (route true [3, 9, 8, 4, 13, 12, 9, 3, 8, 4, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x3f0b0a272f17080b270a0837271f081f0a092f0c0c2f1708272f08092f1f080a27370b083f0c0d0e,
    0x01271709272709372f37090e0b27]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1152 : Checked
    (route true [7, 2, 5, 0, 1, 11, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3,
      9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1388 : Checked
    (route true [6, 11, 8, 5, 0, 3, 9, 13, 11, 7, 12, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x01271f091f0e1f1f08172708090b0f0f081f0917170827092f0e0b0a]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos1597 : Checked
    (route true [0, 3, 13, 2, 11, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01272708371f080d272f08272708270b271f0b27080a0e372f0927270827082f1f0f080b0a0e0d0c]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos1809 : Checked
    (route true [8, 11, 9, 6, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x013f1f2f080e170b172f1f1f0a08091f0b271f0b0c272f2f3f0b270c0a090e0d]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1849 : Checked
    (route true [12, 7, 10, 1, 9, 5, 6, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x3708170b0a2f091f2f1f09081f0b2f1709371f0a172708091f2f0837090d0817370827090b0a0e0c,
    0x01272f1f2f2f0a081f0b0a0e2f17]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos1968 : Checked
    (route true [4, 0, 12, 8, 2, 6, 10, 5, 4, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f2f08091f1f081f27080b0a2f0c]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos1999 : Checked
    (route true [13, 5, 10, 11, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01172f081f0a]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos2109 : Checked
    (route true [7, 3, 13, 11, 2, 12, 8, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f091f0b0f0f082f0b2717090c0a1f171709270b0817170b0f1f0b0e171f0b1f17090e0c0a0d09,
    0x012f0f17081727080f17080e0a09]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos2195 : Checked
    (route true [13, 3, 8, 11, 5, 0, 9, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0117271717080f0b090c]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos2628 : Checked
    (route true [8, 7, 2, 13, 11, 12, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080e0c0d1717081f1f081f0f0e0f080e0c271f0837083f373f0a092717082f17080f080a0e0c0d0b,
    0x0f0f0809170f0a1f080f0f08170a0f080e0c1f270927170f08090e371f083717080a27170a1f0e17,
    0x0117]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos2854 : Checked
    (route true [1, 2, 11, 7, 12, 10, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f0a2f170a2f0908]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2887 : Checked
    (route true [12, 10, 8, 9, 4, 7, 5, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08270a37270a1f09273f080a0c1f27081f091f27080a37270a3f0e171f08091f270827090a0c0e08,
    0x01172f083f0a0f17081f0a171f0817091727080a0c0e1f27]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2939 : Checked
    (route true [5, 10, 7, 9, 11, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0a2f17082f17080a0c372f0a272f0a172f090a0c0e1717082f0a271f0a2727081f1f080a0c0e09,
    0x011f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos3253 : Checked
    (route true [11, 3, 9, 8, 5, 7, 6, 11, 7, 5, 10, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f171708371f080b27082727091708090d2f2f2f090b27082f2f091708090a]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos3292 : Checked
    (route true [3, 5, 9, 12, 9, 7, 1, 4, 3, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f17172f0d0d2f08170a090f173f270b0d170a090c2f08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3294 : Checked
    (route true [12, 9, 12, 9, 7, 1, 4, 3, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3668 : Checked
    (route true [5, 3, 11, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f27081717090a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3702 : Checked
    (route true [9, 1, 7, 5, 9, 12, 3, 4, 9, 1, 7, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6,
      7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d170a093f080b0f173f3f0b3f3f0b0c2f080d170a093f080f173f3f0c2f080d170a093f080b0c0d,
    0x01170f173f3f0c2f080d170a093f080f173f3f0c2f08]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos4013 : Checked
    (route true [0, 10, 11, 1, 9, 7, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f2f08270d1f0a09270a]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos4081 : Checked
    (route true [2, 13, 12, 7, 3, 1, 2, 4, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1708270a271708270a0b2f270b370a092737090c]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4120 : Checked
    (route true [8, 9, 13, 11, 12, 0, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a2f08170e0d2f372727080c0a370e2f1f27080a2f3f0a0c270e082f2f27080a27271f080a080d0b,
    0x011f1f081f17080a1f1f0a0c1f0e37370a082727]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4724 : Checked
    (route true [2, 4, 7, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e1f1709170a1f1709270a271708270a0c0e0d2737170b0e272f080a0b1f0f09170a1f0f0a0b0908,
    0x01171709370a2f1f0a0b270f0a2f0b090f1f080f0a1717093f0a]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4796 : Checked
    (route true [9, 4, 0, 5, 8, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f17080a370e171f17090a171f27090a0817271f080a0d091f1f082f08272f0827270908090b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5347 : Checked
    (route true [8, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos5650 : Checked
    (route true [12, 3, 1, 9, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e0f0f080f0b0f0f0f080f0f080f0f080b08090f0f080f0f080b0f0f0a0f0f080f0908090a0e0c08,
    0x010f0f080f09170f0f0a0f0b083f090c17170f1f0a09]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos6236 : Checked
    (route true [9, 12, 8, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x270a2727080c1727080d09172f1f2f080b2f0d090a0b082f271f0a0b3f27270a0b270c081f0d0c09,
    0x011f2f171f1f0a091f0d0b27271f0a0b0a1f1f081f1f080a1f37]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos6538 : Checked
    (route true [12, 3, 9, 0, 11, 13, 2, 12, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f0a172f080a090c27171f1f080b091f27170a090a172f09370a0817170a2f270a2f17080a090c0e,
    0x01170f0a170f0a1f170a170f080a090e3f37]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos6640 : Checked
    (route true [11, 1, 10, 12, 7, 2, 4, 13, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01272727080b1f1f082717090b0827170a1f370b080a]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos6689 : Checked
    (route true [9, 4, 5, 10, 7, 1, 9, 4, 13, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01171f091f0b171f1f092f0b0a08]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6716 : Checked
    (route true [11, 5, 3, 1, 0, 2, 4, 5, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x271f08090c0e1f1f080b2f2f082f0b272f081f27080b080a173f091f080f1f09270b3f080a170e0e,
    0x011f27081f1f0817]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos6753 : Checked
    (route true [0, 4, 12, 9, 1, 10, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x090a0f1f092f171f0a090a2f1f1f0f08090a0e172f08271f3f0a090a1f17270f08090a0e0d0c090b,
    0x010f1f2f08091f270817170a2f270a0c090a1f1f2f080a272f171f08]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
