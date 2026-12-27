import SPR.N8.Atlas445.Pos071

/-!
# Kernel checks of 817 closed cells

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

/-- 37 leaves below the indicated path. -/
theorem tilePos0404 : Checked
    (route true [0, 4, 9, 1, 3, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0b1f090a0b1f080e270f1f0d1f0b2f0a0c1f081f091f17080b27370d270a17092f370d0b0e2f080d,
    0x01270f080f0f0e1f0b1708170f090a0c0f092f0b1f081f1f0f090b1f0a0f09271717]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos0585 : Checked
    (route true [12, 9, 7, 11, 13, 3, 5, 9, 8, 10, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1727080e090b1f170b171f1708080c1717082f090e1f0f0f0817090e2f1f17091727080e080c0b09,
    0x011f1f370b09171f1708090e172f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos0837 : Checked
    (route true [10, 2, 8, 5, 7, 11, 9, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012f171f0909171f090a1f2709272709090f0f09170f090a082f171f0909370c0d0c3708]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos1026 : Checked
    (route true [4, 12, 9, 3, 8, 0, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0d3727090a0b2f17170817170809370a0b080f0f09170a1f0f081f09270a0b1f17082709270a0809,
    0x01171709270a170f08170f08091f0f081f17080a170f090e1f17090c]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos1049 : Checked
    (route true [12, 4, 2, 8, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f27091f2709170a27171f09090f082f0a090b]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1061 : Checked
    (route true [1, 0, 11, 5, 9, 8, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0f0a0f0f0809170f08170f080a0f0f0a1f0f08090e0d0c0b1f0f081f0a270f09270f082f0a0c0b0a,
    0x010f0f090f1708370a0c0f0f0a0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1197 : Checked
    (route true [12, 0, 4, 2, 1, 5, 0, 4, 9, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5,
      4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1705 : Checked
    (route true [1, 10, 11, 7, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f3f2709082f17092f272f08082709080a]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1744 : Checked
    (route true [8, 9, 11, 6, 12, 10, 8, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x011f171f080c172f2f170c0a090e2f171f080c271717081f0c0a0e0d]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1836 : Checked
    (route true [11, 9, 1, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171727080f1f0837081f1f08170f08080d080c0f0b1709]) (n := 100)
  decide +kernel

/-- 50 leaves below the indicated path. -/
theorem tilePos2018 : Checked
    (route true [2, 13, 11, 5, 0, 1, 3, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f08270f080e0c170f0f090e0f1f09270f080e0c0b0d0f0f080f0e0f0f080f0e0d1709170f0b0b09,
    0x0e0f081f0e0c0f270e0f17091f0e0c0b171f0f0b0e17080f0f091f091f0a0e270f091f0e0f0f0e0a,
    0x010f0f0e17092f0a0f0817170b170a0e170f0b27]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos2145 : Checked
    (route true [12, 0, 1, 3, 13, 2, 4, 5, 8, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f080e0a1717170808270b2f170f08170f080b090e0f0f0f08091f17080b2f1f17080b0f080e0a0c,
    0x0117170f08081f0b171f09170f0b]) (n := 100)
  decide +kernel

/-- 54 leaves below the indicated path. -/
theorem tilePos2236 : Checked
    (route true [2, 1, 10, 11, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f082f0a17081f0f091f0f0a0f270e0b17080e0d0c1f0f080b0f0f0b0a0f0f080f0b0f0a090d080c,
    0x17080a081f090c080f17080a2709170f0a0b0d0f0f0a1708170f080b27090f0f0b0a1708270f0917,
    0x01170f090f0a0f0f0f0a08370a1f09170f0a0b170f2f081f17170a0f]) (n := 100)
  decide +kernel

/-- 55 leaves below the indicated path. -/
theorem tilePos2261 : Checked
    (route true [7, 2, 1, 10, 11, 6, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x08090f17170a081709170f0f081f270f0e080c0817090b0a17170817091f171f08082f090b0e0c0d,
    0x0f08080b37090e0c0f0f0a370b1f09270f0f080817090e0f17081f0f0f080b0f0f080f0b0b080f0f,
    0x0117170f0b082f090f0f0f0b08170927170f1f0a0b082f090a0f0f08170f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos2581 : Checked
    (route true [8, 7, 9, 13, 11, 3, 5, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0d270e271708171f091f080a370e2f2f0b172f0927080a270e0c3f2f17080a2f3f0a0c2f0e0d0b,
    0x012f271f0a09271f0a0c2f27]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos2582 : Checked
    (route true [10, 5, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e081f170a371f17081f0a0b270e090a272f1f1708270a0b270e09172727080927080a0c1727090e,
    0x012f17082f0a2f2f09271f093f0a370e0b092f17082f1708270a0b27]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos2585 : Checked
    (route true [1, 7, 13, 2, 4, 3, 12, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e170f090a170f091f0e1f17090a0c1f0f1f080b270e0f1708170e0a1f1f09170e1f1f090a0c0d0b,
    0x011717093f0a171f081f0a2f0e0d0f270817]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2687 : Checked
    (route true [6, 4, 12, 3, 8, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f2727080a09]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos3035 : Checked
    (route true [5, 10, 1, 9, 4, 0, 12, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09272f2f0a0827090a0c2f0f082727090f090f080a273f09271f0927270a0b0f0f08090f080a0c08,
    0x010f27081f271f0a080a0f1f081f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos3056 : Checked
    (route true [0, 5, 3, 1, 4, 6, 12, 3, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090c2f2708272f08270b09271f0b37271f0e08171f08171f08270e0a0d171f08272708080b090c0e,
    0x01271f0827170b2f171f08370b0a]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos3129 : Checked
    (route true [4, 7, 12, 3, 1, 11, 6, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0a091f1f1f0808371709090b1727090e2f2709172f08091f1f08270a37170a09081f1f090e0a,
    0x0117270a]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3361 : Checked
    (route true [12, 10, 4, 9, 1, 7, 10, 11, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f080b0f173f3f0c2f080d170a093f080f173f2f080d170a093f080b0c0d170a090f3f09080d170a,
    0x01170f170f173f3f0c2f080d170a093f080f173f2f080d170a09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3839 : Checked
    (route true [12, 7, 10, 8, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos4007 : Checked
    (route true [2, 1, 7, 3, 11, 1, 9, 7, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117172f0d0d]) (n := 100)
  decide +kernel

/-- 53 leaves below the indicated path. -/
theorem tilePos4076 : Checked
    (route true [11, 0, 10, 12, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f090a171f081f0f090a0e0c170f0917170a0a1f2f080f090f0f0a0f090a0c080d0b1f1717080a09,
    0x080f0f0a0f091f0f090f09080a0d0f0f090f0f090a0f0f090f0f090a08170f0f090a170f090f0f0a,
    0x010f0f0a0f0f090a0f0f0a0f0f090a080f0f0f090a170f0f090a]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4415 : Checked
    (route true [6, 11, 5, 10, 8, 0, 2, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f092f1f0a0b1f2709081f17090f0f0a0b2f2f0908091f2f17080b2f0f0a09271f0f0809080a]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4917 : Checked
    (route true [10, 5, 7, 1, 2, 6, 4, 12, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f170a270a2f170927170a080f170809171f0817090a271f09170a0e0c]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos4954 : Checked
    (route true [0, 5, 4, 3, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f082717081f093727080b0c1f170b2f080a1f0f0909]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5066 : Checked
    (route true [2, 1, 7, 4, 3, 1, 9, 1, 7, 3, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f270b0d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5308 : Checked
    (route true [8, 9, 0, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos5386 : Checked
    (route true [4, 10, 1, 0, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17082f1f080b2f1708090a1f270a1f1f0a27080b1f1f0a2f08091f0f081f1f0a0b271f0a090a0e0d,
    0x012f0f0f080a0f0f0a0a2f170b0f0f0a0a0e3f2f1f080b3f091f270a2f090827]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos5645 : Checked
    (route true [12, 10, 8, 2, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x091717090a0c170f0a0f080f0f090a0f0f091f0f082f0a0b0f0f0a080f0f09170f080a37080a0c0e,
    0x010f0f08170a170f080f0f08]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5831 : Checked
    (route true [13, 11, 9, 5, 10, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a0c0f0f0f080a0f0f0a17090a172f2717090a0e1727080f17080f0f080a170f0a090e0a0c0d0b,
    0x01171f17090a271f27081717080a0e0a0f0f0f080a0f170a0f17080f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos6079 : Checked
    (route true [3, 8, 2, 4, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x01371f27080e]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6458 : Checked
    (route true [3, 0, 2, 4, 1, 5, 3, 7, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x08170a271f092f0b0e09371f0b1f1708370a3f0c0e271f09170a1f1f092f0a1f1f08370a0c0e090d,
    0x01371f0b1717082f0a271f0a0c0e1727]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos6682 : Checked
    (route true [9, 4, 6, 5, 10, 0, 1, 9, 4, 13, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0117171f091f0b2f080a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
