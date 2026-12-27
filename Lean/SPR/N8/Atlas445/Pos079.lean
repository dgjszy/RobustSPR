import SPR.N8.Atlas445.Pos073

/-!
# Kernel checks of 700 closed cells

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
theorem tilePos0263 : Checked
    (route true [7, 5, 1, 2, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos0470 : Checked
    (route true [7, 8, 10, 11, 5, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0d0e2f0b2f1f0b0a2f37082f0a272708092f27080e3f0b1f1f082709270e370b0d272708270b0a0c,
    0x0127270827092f0a1f1f082f0b1f1708]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos0586 : Checked
    (route true [6, 10, 5, 9, 8, 10, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01270f08271f08091708]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos0804 : Checked
    (route true [0, 2, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01170f08]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos0976 : Checked
    (route true [0, 4, 3, 1, 9, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f0f0a2f17080d]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos1240 : Checked
    (route true [6, 12, 7, 1, 3, 4, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f1f2f0808091f1f09171f1f080908170e2717170808171f1f0908090b0a1f0f3f090a0c]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos1364 : Checked
    (route true [1, 0, 3, 9, 11, 13, 7, 5, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01272f1f09082f2f0b0d2f09]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1466 : Checked
    (route true [7, 10, 1, 11, 13, 9, 12, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x370e2f2f2f0908172f080c2727090e0a1f2f09270c2f0e1f27081f270908171f080c1f1f080e0a0d,
    0x011f1f09]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos1656 : Checked
    (route true [12, 6, 8, 3, 9, 11, 7, 5, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x270a0827092f0b1f2f082f1f0e270908171727080827090b2f2f170908171727080817090b0a0c08,
    0x0137272f1f2f080c]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos1746 : Checked
    (route true [11, 13, 12, 10, 8, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f270f1f081717080f08270b08090e3f1717080f0f080a0e2f0b1f170f08081f0a171f080b090a]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2029 : Checked
    (route true [9, 13, 11, 5, 7, 1, 3, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0f0f0e270f0e0c0f170e0f1f080f0e0c0d083709081f09]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos2303 : Checked
    (route true [5, 0, 8, 2, 6, 10, 5, 4, 13, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x37270b08090a0f1f081f090b171f080f17080f1f0809081f171709082f1709090a1f372709080b0c,
    0x0e081737170908091f0f092f1709170f090f17080c0e0837170b27170b1f170b1f17090c0e080d1f,
    0x01172f1f2f09]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos2318 : Checked
    (route true [9, 1, 10, 6, 12, 4, 8, 5, 0, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f171f2f0808370b2f090c371708272f081f0917080f0f08170b0e2f1708270e370b27080d0c08]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2360 : Checked
    (route true [12, 11, 8, 12, 7, 3, 2, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f0e170e1f0a0f170a0f091f17080a0b0f0f080f0e0f0a0f0f081708170a0f0e0b0f0908]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2407 : Checked
    (route true [7, 5, 10, 8, 11, 3, 7, 12, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01172708270f090a1727081f0f090a0e2717091f1f0a17090a1f17092f17090a0e0c]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2459 : Checked
    (route true [1, 9, 11, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27090a082717080d271f1f081f090a271f081f370a37082f0d271f08090a0c2f3709081f17080d0b,
    0x01272f1f082f090a271f082f271f080a2f2708090a0c272f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos2579 : Checked
    (route true [3, 1, 7, 9, 13, 11, 3, 5, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1708092f0f17080b2f090a171f08171f080a0e0c2f2f0a2f2f0a0e2f37082f3f080a1f2f090e0c0d,
    0x010f1f08171f080a1727081727080a0e271f2708080f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos2671 : Checked
    (route true [7, 10, 1, 13, 9, 4, 0, 12, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170e080a2f17092f0e172f081f090a0c2f1f091f1f0a170e1f090a1f3709171f082f092f0e0a0c0d,
    0x010f17080f0f080e170f0f08]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos3132 : Checked
    (route true [9, 10, 1, 11, 6, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b1f17080e0c3f171f090a2f270908171f2f0a091f0e0c08172737090f27171f0a0b0908170e0a0d,
    0x011f1717080a1f170f090a0b272f080e271f17080a171708271f0909]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos3194 : Checked
    (route true [4, 5, 5, 3, 2, 1, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b27080a2708172f172f0d1f17270d090c09172f0d0b2f172f0d172f0d0c370b090a0d2f080f0809,
    0x012f2709270b27082f270927]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos3248 : Checked
    (route true [0, 6, 11, 7, 5, 10, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x092f0f082f0a0f0f081f0a37270a271f09090d0c0b0a0f0f091f0a2f1708270a1f0f093f0a0b0d09,
    0x0127170917170937090c170f0a17091f270a2f091717093f0a3f08271f0a090c0d0b271f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos3546 : Checked
    (route true [11, 5, 9, 1, 7, 5, 9, 12, 3, 11, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5,
      5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f173f3f0b3f3f0b0c2f080d170a093f080f173f3f0c2f080d170a093f080b]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos3563 : Checked
    (route true [12, 3, 4, 9, 1, 7, 10, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f173f0d2f08170a093f080f173f3f0c2f080d170a093f080b0c0d170a090f37090f0a080d170a,
    0x01170f170f173f0d2f08170a093f080f173f3f0c2f080d170a093f08]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos3594 : Checked
    (route true [11, 5, 1, 7, 4, 6, 7, 3, 2, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x012727172f0d09270809370827172f0d0937080b2f1f172f0d091f0817270d0b092f080a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3600 : Checked
    (route true [13, 7, 3, 2, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4048 : Checked
    (route true [2, 0, 4, 1, 10, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos4176 : Checked
    (route true [8, 3, 0, 9, 4, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f172f081f0b2f0d091f0c]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4410 : Checked
    (route true [13, 4, 5, 3, 8, 0, 2, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a09083f0b271f091f1709091f17090b1f1f091727080a272f0a0b0f0f09270a2f1f090b09080a,
    0x01271f09270b27270a2f0b3f2717]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4635 : Checked
    (route true [3, 12, 13, 9, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01172f0f17081f091717080b0a0e3f171f081f1708083f0d2f2f3f080a09171708171f08090b0e0c]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5100 : Checked
    (route true [2, 1, 7, 10, 4, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117172f0d1f080d]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos5469 : Checked
    (route true [3, 6, 9, 5, 4, 3, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f08371f091f27082f0b0817170817080d0c0f0f27080a09]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos5548 : Checked
    (route true [6, 9, 4, 5, 3, 8, 2, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f370a171f080f1f080f17080a0b3f273f1f0a090b0809]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5661 : Checked
    (route true [12, 10, 8, 9, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f080f0f080f0f08090a270f081f080f0f080b2f0f0f0a0b0f0f08170a090f0f08170a080a0c0e,
    0x010f0f0a0f0f090f0f080f0f0f08090a0e0c]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos5871 : Checked
    (route true [7, 3, 1, 9, 4, 12, 10, 0, 1, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x013f1f0b1f27082f0b2f2f090a0e2f1f0b2f0a272f080e0c2f1f0b2727080e3f170e0c0d]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos5958 : Checked
    (route true [4, 7, 1, 9, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x0e0e170b273727270e09082f2709170b1f27082f0c270e2f2f091f0b09080a170b2f2f08270b0e0d,
    0x011f1f27081f27083f09082f0b0a2f2f1f2708080a27]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos6037 : Checked
    (route true [7, 3, 1, 9, 11, 5, 10, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x012f1f0b2f0a2f0b]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos6719 : Checked
    (route true [5, 10, 1, 0, 2, 4, 5, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x08090a170e0e1f1727081727091f1f0a080b091f272f271f0a080b090a170f1f09270a1708090e0c,
    0x01271727090b1f1717090b0817170827171708090b0a171f1f0a09170817270f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
