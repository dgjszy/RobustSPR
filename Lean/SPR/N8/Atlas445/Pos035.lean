import SPR.N8.Atlas445.Pos029

/-!
# Kernel checks of 839 closed cells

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
theorem tilePos0078 : Checked
    (route true [12, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos0095 : Checked
    (route true [11, 5, 1, 0, 2, 11, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f09090f0f0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a,
    0x010f0f0f0f0f09090f0f0f09090a0f0f]) (n := 100)
  decide +kernel

/-- 83 leaves below the indicated path. -/
theorem tilePos0169 : Checked
    (route true [2, 5, 0, 4, 2, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos0479 : Checked
    (route true [2, 0, 5, 8, 10, 4, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f2708270a3f092f2f2f0b08172708090b3f1f27082f090b0c2f2f171f09080b270c0e]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos0531 : Checked
    (route true [3, 11, 5, 9, 8, 6, 5, 4, 3, 2, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f081f0e0c0d0817170b17371727090c0b080a272f17090c171f0a08171f1f0b171f0a080b0a0e09,
    0x012f2f170b0e1f171f080c17172f080b0e0a3f1f0f080f270b0c1f0f0817]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos0554 : Checked
    (route true [3, 11, 6, 5, 2, 8, 3, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f0f081f0c170e0d082f2f1717090c1f1f0a270e0d080f2f0f080b1f0e171f170b0b1f0e0d080a09,
    0x0137271f082f0b0a37270917170b170e]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos0684 : Checked
    (route true [2, 0, 1, 10, 4, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f1717080b2f092f1f0e1f2f081f090b0d]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos0695 : Checked
    (route true [3, 11, 12, 9, 0, 8, 10, 4, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x090b081f1709371f0b270f1f080b0c080d0a2f3f170a1f0b0809171f08372f0b082f271f0b08090e,
    0x01173f370e170b08170f09171f082717]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos0858 : Checked
    (route true [7, 4, 9, 7, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x270d1f172708091f171709091f2f08272f0909080b1f171f090b0d2f271f1f0a090b270d0a270c09,
    0x011f1727090b2f0a1f0c]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos0869 : Checked
    (route true [2, 12, 8, 10, 0, 11, 9, 7, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f1f091f0a1f2709270a0c]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos0931 : Checked
    (route true [13, 11, 7, 9, 1, 5, 10, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01170f091f17090f090b170a]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos1333 : Checked
    (route true [4, 5, 0, 8, 10, 2, 13, 11, 12, 7, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x08170c37090827270c2f090b1f171708082709271f170c0f09080b0a1f2709270e1f1f082f080a0e,
    0x013717091f27]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos1537 : Checked
    (route true [11, 12, 8, 10, 13, 4, 5, 0, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f170b1f082f17081f091f17081f090b1f080a2717081708270f081f0917080a0e]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1876 : Checked
    (route true [3, 7, 9, 5, 1, 6, 5, 10, 7, 4, 5, 9, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 55 leaves below the indicated path. -/
theorem tilePos2021 : Checked
    (route true [11, 12, 0, 1, 3, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f0f080f0e270a0f08170e0c0f170e0f0f09170e0c0b0d1f0f0a170e170b090a2f0f09370b0f080e,
    0x08270b09170f081709270a2f0f080e1f1f0b170a0f0e0c270f0f090e0b0f270e170a0f08170f090e,
    0x0117170e0f081f0e0f0f0f0809270e0f27090f080f0e0c0d0f0f080f0e17]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2247 : Checked
    (route true [12, 0, 3, 1, 4, 6, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01170f092f0e0f08270e0f1f0e170e1709270f080b170f090e2708370f0f090b0f081f0e0c0a]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos2444 : Checked
    (route true [8, 9, 4, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f173f091f0e0a270d27172f2f09091f08270d270c0e172f370b2f08270e2f0d091f0c0e270d0b]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos2573 : Checked
    (route true [6, 11, 3, 5, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011727091f08173f090a1f0e]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos2757 : Checked
    (route true [2, 13, 5, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f2f0b0e370a1f17081f0b170a091f271708090c]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos2792 : Checked
    (route true [12, 3, 6, 2, 11, 7, 5, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0817270809171f08171f08091f17093f270908171f0837090d0b0a2f171f08090c272f0a1f090908,
    0x01172f082f091f27080c3709171f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3630 : Checked
    (route true [8, 7, 10, 4, 1, 9, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3711 : Checked
    (route true [12, 9, 12, 10, 4, 9, 1, 7, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4418 : Checked
    (route true [11, 12, 10, 8, 0, 2, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09080f0f09370a170f0a17170809080a170f080f0f0a0b2f0e0f0f08170a09170f0a170f09090a0e,
    0x011f0f0f090b0f0f0a091717090f0f0a0b0f0f0a]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos4827 : Checked
    (route true [10, 2, 1, 6, 11, 5, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f082f0a171709271708090c271f090d1f170a1f091f0d08]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos4888 : Checked
    (route true [9, 8, 10, 6, 11, 12, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1717091717080f0f080917171708090c17171708090d080a]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5013 : Checked
    (route true [10, 9, 1, 7, 3, 11, 1, 9, 1, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6,
      7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080d170a0937080d170a3f27080d170f173f3f0c2f08172f0d0b0d170a0937080d170a3f27080d0c,
    0x01170f173f3f0c370b2f]) (n := 100)
  decide +kernel

/-- 57 leaves below the indicated path. -/
theorem tilePos5633 : Checked
    (route true [0, 5, 3, 1, 2, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e0d0b1f17081708170f0a17080f1f08170a0f0f08080d0b091f1709170f080f0a0b27090f080a0c,
    0x0f080f0f080a0c0e170f080f0f080a0f0f080f0f080a0f0f08170f0a0b170f0a081f0f0f08090a0c,
    0x010f0f080f0f080a0f0f08091708270f080a170f0a1708170f080a0f1f090f1f0917]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos5817 : Checked
    (route true [4, 2, 5, 10, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171f090c0d080b171717092f2f09080b0a2f1f090f170817092f1f08170908171f081f090a0b090e,
    0x012f0f2708171f08091717090a0b1f1f080f1f080f1f08090f0f08170f08091f170a2f170a09]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos5834 : Checked
    (route true [4, 9, 12, 10, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f081f17080a090f1f080f0f090a0f0f08170b0f17090a081f1717080a0f1708170f090a08090b0e,
    0x010f1f090f17080f1f080a0b2717081717080a1f]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos5846 : Checked
    (route true [11, 10, 8, 0, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f1f090b1f0f08170f08090a]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6033 : Checked
    (route true [3, 8, 9, 4, 5, 10, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x011f1f082f0a370b2f1708370b0c272f081f0b2f1f082f0b0e2717081f0b2f270b0e0c0d]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos6061 : Checked
    (route true [0, 9, 11, 12, 10, 7, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x2f091f27080a1f170b1f1f0b0a0e0c0d0f170a2f0b2f1f092717080a2f170b1f170b0a0d0c093f0b,
    0x0127170a0f0f081f17080a0e0f0f09370a1f27082f17080a0e0c0f0f091f0a1717082f1f080a0e1f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6391 : Checked
    (route true [5, 7, 3, 1, 9, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f0e1f2f1f080a170e080d1f370e0b092717080e2f1708272717080a2f08370e373f080b09270e0c,
    0x012f271f080d3708370e1f2f082f3f0908372f09]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6393 : Checked
    (route true [0, 10, 1, 9, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x272f0a08090a1f0f080e2f1f170827270a27080a091f0e0c2f271f270a1f080a171f0a0c09170e0d,
    0x011f1f0b27082f37272f090b]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos6761 : Checked
    (route true [10, 1, 7, 4, 6, 5, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x012737092f0e170f08371f0a0b2717080c1f17080e0d2f37090a]) (n := 100)
  decide +kernel

/-- 50 leaves below the indicated path. -/
theorem tilePos6807 : Checked
    (route true [9, 3, 8, 0, 11, 5, 9, 1, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0a0b0e0f17090f0f090a171f08270a0f17090f0f090a09081717091f1f090b2f2f1f080b080e0c0d,
    0x0f090f0f090a080f0f09170f080a1f170a080e0c0f0f09270a17270b1f270b09081f27090f0f081f,
    0x010f0f090f0f090a0f1709170f080a0e2f170a0f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
