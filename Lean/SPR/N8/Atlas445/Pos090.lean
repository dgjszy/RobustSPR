import SPR.N8.Atlas445.Pos084

/-!
# Kernel checks of 720 closed cells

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
theorem tilePos0234 : Checked
    (route true [7, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos0410 : Checked
    (route true [5, 4, 9, 8, 3, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x2f1f2f08090c0e080a092f1f0c3727271f0c09081f2f0c272f17080b272717080b0d080a1f0e090e,
    0x011f37082f2f3f27271f170808090c0e083f2f37]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos0419 : Checked
    (route true [11, 12, 7, 1, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011717080f0f080e170927170b170a1f0f080e17090b17270b0a]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos0422 : Checked
    (route true [0, 3, 13, 9, 4, 5, 8, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x372f1f17080b0e1f17081f17080b1f1f170817080b0e0c0d2f2f09271f17080b271f0f080b0d0c0a,
    0x012717081f270b27080e1f1f091f17080b272f1f0817080b0e0c]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos0467 : Checked
    (route true [5, 4, 0, 8, 10, 11, 5, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012727083f0917270827090b271f080e1f270b370e0a]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos0726 : Checked
    (route true [7, 12, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0a0f1f08271f2f08090a091f0b172f083f092f27082f0b0a2f0b1f17091f1f0a0a270b09080c1f0b,
    0x0f0f090f1709090a1f0b171f080f0f09170b0c0f0f0a1f0b0a0f0f08170f090a0908270b2f171f09,
    0x01172708]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos0842 : Checked
    (route true [1, 12, 7, 11, 9, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x010f17090f2f090b171f0a0f0f092f090f0f0f090a1f090f0f17090a27090d0c0b0f080a0f08]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos0926 : Checked
    (route true [0, 9, 1, 5, 10, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012f1f0f090b270d1f08170a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1203 : Checked
    (route true [7, 4, 9, 1, 5, 0, 4, 9, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5, 4,
      3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos1437 : Checked
    (route true [4, 2, 13, 5, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127171f2708170e170d2f08090b]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos1696 : Checked
    (route true [5, 10, 8, 11, 0, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x08090a0c1f2f092f083f3f093f270e272708090b271f090d2f2f0a080a1f1f1f08271f080a090c0e,
    0x01271f082f1f082f0b27080a1f271f08092f2f37]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos1711 : Checked
    (route true [10, 2, 11, 6, 0, 12, 8, 10, 11, 7, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9,
      1]) := by
  apply checked (s := stream [
    0x01271f091f092f1f0a370c1f2f080e2f170909081f27081f092727092f0e1f270809080d]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1925 : Checked
    (route true [2, 11, 13, 5, 0, 8, 2, 10, 4, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x08272709081f1f080e092f172708270c370e0837272f091f0e080d371f27082f091f27080e08090b,
    0x011f1f08272708081717080e2727]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos2163 : Checked
    (route true [11, 12, 8, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f080f0f080a0f0f0a090c0f0f08170a0827171708080b37170b0f27083f081f1f0f08080b090e0a,
    0x011f2f171708170b0809171f080f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos2717 : Checked
    (route true [10, 12, 8, 9, 11, 7, 5, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a171709171f080a2f0c0e1f2f082f0e3f09171f0817090a2f1f090c1f2f092727080a3f0c0e08,
    0x01171f0817091f0f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos2763 : Checked
    (route true [0, 2, 11, 6, 12, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x093f0a17371f0a090f1f090a3f1f0a0c0e27272708092f0a2f1737090b1f17080a2717080c0e0d0b,
    0x01271708270a371f0a0e1f2f170a]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos3046 : Checked
    (route true [11, 7, 12, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f080a080f37080b2f0f09090f0f0a1f0f0a0f0f080a080f0f0a271f0a0f27080a080b170f0a090a,
    0x012f1717]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos3228 : Checked
    (route true [8, 7, 4, 5, 10, 9, 8, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x372709080f271f2f082f08090d0c0b0d1f1f271f08091f0c273f2f0a092f270908171f090c0b0d0a,
    0x01173f2f2708092f2f0808173f090c27270837093f3f090a]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3339 : Checked
    (route true [2, 1, 7, 3, 4, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f27082f0b0d]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3368 : Checked
    (route true [8, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f091f08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3430 : Checked
    (route true [12, 9, 1, 7, 5, 9, 12, 3, 11, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5,
      5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3937 : Checked
    (route true [12, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4448 : Checked
    (route true [12, 2, 3, 1, 0, 11, 7, 2, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080b1f0f090a1f1709170f090a1f27081f0a1f170a09080c1f0f090f0f080a1f2f09271f09090c0e,
    0x01170f17]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos4467 : Checked
    (route true [5, 1, 3, 0, 11, 7, 9, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117171717090a270d1f17082737090a0c1f1717090a172709172f0a090c0e0a]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4568 : Checked
    (route true [0, 12, 3, 8, 9, 4, 0, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2708270b37370b1f2708090a2727270809371f1f08090a0c271f1f08092f2f2708090a272f0a0c0e,
    0x011f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4990 : Checked
    (route true [3, 4, 2, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2708092f082717270d092f080b0c27172f0d1f08370b172f0d1f083f0b0c092f080a0d09272f0908,
    0x013f270817271f172f0d091f0817270d0b092f08271f172f0d09]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos5513 : Checked
    (route true [0, 13, 11, 9, 5, 3, 8, 2, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f37170a0917271f08091737090a370f17081f0a2f0e091f1708270e0c37372f082f0c090a0d0b]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5948 : Checked
    (route true [4, 10, 8, 2, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x0b2f1f081f1f080b080a27271708370b1f0e090e272727082f08370b0937371f083f0b090a1f0e0d,
    0x012f27170b2f270a0809270b271f27080927]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos6029 : Checked
    (route true [12, 3, 0, 1, 9, 4, 5, 10, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x01271f08270b1f2f0b082f17080a2f17081f1f1f080b270a090e2f1f081f1f1f080b1f0a090c]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos6110 : Checked
    (route true [8, 10, 11, 13, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x01171f08171708270a170f170a093f0f27092f0a090d0c1f0b0a]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6162 : Checked
    (route true [2, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f27090c2f271f090c090b1f1f1f090b08270a1f2f09270d3f272709370e0b09371f0d08370a0c0e,
    0x012f2f0b2f3f092f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos6286 : Checked
    (route true [6, 11, 12, 7, 3, 1, 2, 11, 6, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01171f270a09]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos6797 : Checked
    (route true [9, 3, 1, 0, 4, 5, 9, 1, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x1f090c0e1717091717090917170a17170a09081f37090c170f08270a2f270a092f170f08090c0e0d,
    0x010f0f090f0f090a0f17090c170f08370a171709081f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos6857 : Checked
    (route true [12, 3, 0, 2, 4, 13, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x08170f0a1f0f0f08080b090f0f0a170f080f0f080f0f080e0b090a1f0f0f080b0f170f08090a0c0e,
    0x010f0f081f0b1f0f0f080b0f0f080c0a170f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos6902 : Checked
    (route true [7, 11, 13, 9, 5, 10, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f0f08090a0c172f082f0b170f1f0809171f091f270a09080a0f2f090f1f081f1f0a090a0c0d090b,
    0x010f171f0a0917172f08171f080a090a172f0a0f0f080f0b0f0f080f1708090a0f17090f]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos6937 : Checked
    (route true [12, 2, 1, 10, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x270f0f08090e0d1f1f090a090b08172f09170f0a27170a090b17270917170a171f08270a090b080c,
    0x091f0a0b17171f090b171f090a09170f0a171f08170a091f170a1727080a1f0f0f0809270f0f0809,
    0x01172f090f17]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
