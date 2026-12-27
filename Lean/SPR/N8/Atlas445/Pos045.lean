import SPR.N8.Atlas445.Pos039

/-!
# Kernel checks of 771 closed cells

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

/-- 8 leaves below the indicated path. -/
theorem tilePos0349 : Checked
    (route true [8, 11, 13, 12, 9, 8, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f3f0c27272f0d1f370d1f0b0c090e]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos0650 : Checked
    (route true [1, 10, 12, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f081f0a270e372f0f0f080b081f17080e27090b0d1f171f080b0a0c27171f270b0b0c170a170e08,
    0x010f0f081717080b17093f0a1f17081f0e2f0f0f0f08080c270a170f080e17090b1f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos0703 : Checked
    (route true [6, 5, 9, 4, 0, 8, 10, 11, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0127170a1f1f092f0a081f2f082f170a08091f1f090f1f08370a1727080b0827172f08170b08090b]) (n := 100)
  decide +kernel

/-- 83 leaves below the indicated path. -/
theorem tilePos1128 : Checked
    (route true [9, 5, 0, 4, 2, 1, 5, 0, 4, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0,
      5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1139 : Checked
    (route true [7, 4, 9, 1, 5, 0, 4, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4,
      3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos1268 : Checked
    (route true [11, 12, 7, 2, 1, 10, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x272708081f091f3f080a2f1727082f0a1709080b1f1f082f0a2f091f0e272f1f27090c082f090b0e,
    0x012f]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos1436 : Checked
    (route true [6, 5, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127171f1708090a]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos1743 : Checked
    (route true [1, 9, 11, 6, 12, 10, 8, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x270f0e0c17081f0f081f0c0f080e0d081f1f1717090c0e0f0f080f0f080e170f082f0f080e0d080b,
    0x270f1f0817090a0c1f170f0b1709081f3f170e0a3727090c0d0e0f0f0e0f080f0f08170c0e170f08,
    0x011f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1885 : Checked
    (route true [3, 5, 7, 11, 5, 9, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos1900 : Checked
    (route true [0, 1, 9, 10, 4, 5, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x17270827090b2f371f0b090c1f171f0809270c0e1f27081f1f082f090a3f0b3f2f0b0c1f27080e0d,
    0x011f1f08171f08091f2708272708082f0e2f3708090a]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos2073 : Checked
    (route true [4, 12, 0, 9, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01170f1f090b1717090f08271f080f0e17080b09]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos2090 : Checked
    (route true [2, 5, 0, 3, 13, 11, 2, 5, 8, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0827170f080e0f0f09080b170f091f0e0f080e0f0f090f08170f081f0e0f080b1f0f17090b0e0c,
    0x01170f081f09]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2586 : Checked
    (route true [8, 7, 13, 2, 4, 3, 12, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f270a170f08170e170f080a170f081f0a2f0e0c2717082f0a2f0e371f0a0c0d0b]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos3023 : Checked
    (route true [12, 3, 8, 2, 4, 7, 5, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a1f2f082709271f0a27090a0c171f081f091f27081f090a171f08171f08093f171f08090a0c0e08,
    0x0127270a270f09270f090a0c171f08171f080a2717092717090a0c0e1f2f081f2f08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3427 : Checked
    (route true [2, 1, 7, 5, 9, 12, 3, 11, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9,
      1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3813 : Checked
    (route true [12, 9, 12, 10, 11, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4102 : Checked
    (route true [9, 13, 4, 12, 7, 3, 1, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x37270a271f08370a171f090e0c271f081f1f080a081f2f0a2f370a080b271717080a1727080b090d,
    0x01371f2f080a271f0a3f2f0a1f0e0c082f27090b1f270a1f0b09]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4147 : Checked
    (route true [1, 13, 9, 11, 12, 7, 10, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17080a1f1f09080d271f0a271f080a2f1f081f1f080a08271f0a2f1f08271f080a0c1f270a080d0b,
    0x011f17091f17080a271f0a083f1f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4168 : Checked
    (route true [13, 12, 3, 1, 0, 2, 4, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f2f082f0a370b271f091f0b0908173f090c272709370b2727092f0b2f2f081f0b09081717090c0a,
    0x011f1f091f09270b]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos4325 : Checked
    (route true [3, 2, 13, 11, 5, 0, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x270f0a2f0e1f1f081f0a270e0c1f27081f0a270e2727082f0a1f0e0c080d2f170a272f0b370a0809,
    0x010f0f080f0a1f17092f0a0c0f2708170e171f080a1f1f09171f080a2f0e0c08]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4403 : Checked
    (route true [12, 10, 1, 0, 9, 4, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012727092f0b1f170a1f0f09092717090c170f0a170f09091f17090c0e0a]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos4492 : Checked
    (route true [8, 7, 11, 7, 2, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17090a083f171f0909171f091f170a09080c0d0b371727081f0a0f0f09270a0f1709270a0c0d0b0a,
    0x1f0a0f0f09170a0f0f090f0f080a08371f270809272f0817170909080c0f17090f0f090a1f270917,
    0x012f]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos4579 : Checked
    (route true [3, 1, 0, 9, 4, 7, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137270927170a27171f080a372f0a2f0b0c0e0d]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4868 : Checked
    (route true [5, 1, 3, 6, 4, 12, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1709090c0e0a2f271f082f090a0f17090c271f0a271f082717080a0b1f0f080c1717082f0a090a08,
    0x011f171f0827090a171f082f0a1f1f082f0a171708270a09170f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5294 : Checked
    (route true [8, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos5441 : Checked
    (route true [0, 8, 3, 4, 9, 12, 0, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0f17080927370a17170a090a17270a0e1f0f1708092f1f17080a2f1717080a090a0f1f0a0e0d0c,
    0x0127271717080a0a]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos5890 : Checked
    (route true [13, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012f1708170b272f170b2f0c270b3f270b170a27170b0b090e2f37270b090d0c1f0a170b]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5994 : Checked
    (route true [7, 10, 2, 4, 12, 7, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x0117270927270909270b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos6126 : Checked
    (route true [3, 7, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos6128 : Checked
    (route true [8, 0, 2, 4, 5, 10, 7, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x08170f080a370b2f1f081f0b0c0e171f09171f090a270b1f1f081f1f080a370b27270a270b0c0e0d,
    0x013f0f17090a1f0b170f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos6336 : Checked
    (route true [5, 1, 10, 7, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0117372f370a0e2f0d091f3f172f081f2709080b090a1f1f0a0c]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6365 : Checked
    (route true [9, 13, 4, 12, 0, 3, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f17080b1f0e37270a2f0e1f27092f0e272f0a1f17080c270e0d0b0937270a2727370a09370e0b08,
    0x012f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6384 : Checked
    (route true [0, 12, 10, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x170a2f1f17082f0a0b0927172717080b090a1f170a0e1f1f271f0a0b091f271f0a090a2717080e0c,
    0x011f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos6486 : Checked
    (route true [3, 1, 11, 6, 5, 3, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f171f080e272f27090e2f271f080e080d]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos6579 : Checked
    (route true [4, 12, 10, 1, 0, 2, 11, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x09171f081f2f08090b0e273f091f1f091f270909080a37270a170f082f0a09272f092f1708080a0e,
    0x01171f09272f0909171f]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos6671 : Checked
    (route true [6, 10, 5, 0, 2, 4, 13, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a1f170a0e1f1f08270a090d0b272f09271f0a0b083f170a1f1709170f080a0b1f2717080b080a0c,
    0x011f1f0f080b1f081717090a2f1f091f170a1f170a090c170f0a170f08170a0f0f0a090c2717]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6707 : Checked
    (route true [11, 2, 12, 10, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01170f170f080b1f0a1727090f0a080c171f170f08090b0f0f090a0e]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
