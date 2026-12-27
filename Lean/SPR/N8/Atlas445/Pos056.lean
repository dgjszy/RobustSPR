import SPR.N8.Atlas445.Pos050

/-!
# Kernel checks of 774 closed cells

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
theorem tilePos0129 : Checked
    (route true [12, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos0309 : Checked
    (route true [9, 8, 3, 5, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f1f08170c090e080a091727170f08080f0c170e090c171f2f081f27080a090f1f090c0d171f090e,
    0x01271f0c2f370c1f1f17080e2f170e0c171f170c090d082f3f0c1717082f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos0343 : Checked
    (route true [9, 1, 11, 13, 5, 9, 8, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0e090e1f271f17080809172f0917080e0c2f1f1f17081f0e090e17271f0c0917270f080b0e0c0d08,
    0x0137273f2f27090c080e2f2f271f081f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0377 : Checked
    (route true [2, 8, 7, 3, 11, 13, 9, 12, 8, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x170f080b170f081f17080b0c3f3f17080b1f0f080c0e2f270b1f1717080b0c171f17080b1f0c0e0d,
    0x011f0f08]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos0521 : Checked
    (route true [7, 9, 10, 8, 6, 12, 4, 9, 10, 13, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011727081709270b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0708 : Checked
    (route true [3, 7, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos1000 : Checked
    (route true [12, 3, 7, 8, 9, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x08170a0c1f0f1f081f0b0f0f08270b0e0c0b0f17081717080b090f0f0a27170a0b0f1f0b090a080c,
    0x010f0f0a0f0a0f0f0a2f170b0b0f0f080f170a0b0a0f2f0b0f170f090b0a090f0f17]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos1450 : Checked
    (route true [2, 5, 0, 3, 11, 13, 2, 12, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x17081f1f08270a09272f092f1f0a092f170e080b1f1f170f08090b1f080c1f170f090f080b170c0e,
    0x011f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1579 : Checked
    (route true [12, 1, 7, 3, 13, 2, 4, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b0a273f2709082f0b0e1f3f1f09081f0b1727081f09370b0a1f27270908172f08371f090b0a0e0c,
    0x01372f17]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos1710 : Checked
    (route true [3, 2, 11, 6, 0, 12, 8, 10, 11, 7, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9,
      1]) := by
  apply checked (s := stream [
    0x0117270817091f2f081f0b2f2f092f0c0e2f170909082717091f2f082727090e17270809080d]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2118 : Checked
    (route true [2, 13, 4, 5, 0, 2, 1, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0e0f0e1f09170f0e0f170e1f0e0f0f0b0f09170f080e0d0c0f0f08090b1708]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos2252 : Checked
    (route true [6, 11, 5, 7, 2, 10, 1, 4, 6, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01170f0817090f37081f093727080a0b]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos2315 : Checked
    (route true [13, 5, 4, 8, 5, 0, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01372717082f37090a0c270d1f0b2f1717080a090f0b]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos2474 : Checked
    (route true [6, 11, 7, 12, 3, 1, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f17170808171708092f0e17170817090a]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2482 : Checked
    (route true [6, 8, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271708270f080a]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos2620 : Checked
    (route true [12, 10, 8, 7, 2, 13, 4, 12, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x1708170e0927170f09170e090d0f0f090f0e08271f08170f080f0f080f080b090a2f270a0f080e0c,
    0x012f17080f0f081f17090809170f081f0917080a270f09170e0f080e1f17080f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos2711 : Checked
    (route true [1, 9, 11, 7, 5, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f0a1f170a27090827170a2f1f0a2709082f1709171f08270a080d0b]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos2888 : Checked
    (route true [11, 7, 5, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f1f0a081f270817170a080d0e0c370f0a1f171f08081727080a0c0b3f170a09171f080f0a170b0a,
    0x010f1708270a171708170a270f09]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3165 : Checked
    (route true [3, 8, 4, 0, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0937090c0d271f092709170f082f090d0e271f082f0a270e2709082717082f0b1f09270f09080a,
    0x01171f0a2f0b1f17082f0a0c2f09271f081f0f080a170f080927]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos3244 : Checked
    (route true [3, 1, 7, 6, 4, 7, 5, 10, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x370d0b2708170a1f080d090c0e0d172f080f171f171f3f0f080b0d09270c2f0a17080d1f0c0d090a,
    0x010f1709271f0927272f270827081f1f080a2717370d09270809372f0a080d0d17171f17]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos3458 : Checked
    (route true [12, 3, 4, 9, 1, 7, 6, 11, 10, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f173f2f080d170a093f080f173f3f0c2f080d170a093f080b0c0d170a090f37090f0a080d170a,
    0x01170f170f173f2f080d170a093f080f173f3f0c2f080d170a093f08]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos3528 : Checked
    (route true [11, 5, 9, 1, 7, 5, 9, 12, 3, 4, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5,
      5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f173f3f0b3f3f0b0c2f080d170a0937270a080f173f370b3f370b0c2f080d170a093f080b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3662 : Checked
    (route true [2, 1, 7, 5, 9, 12, 10, 4, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6,
      7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4372 : Checked
    (route true [11, 5, 0, 1, 10, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f27270808171f0809171708370a171f08171f080a0b17170a090a1727092f171708090a0e]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos4493 : Checked
    (route true [1, 4, 0, 9, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e2f27091f17090927270a1f0f082f0a090d270f080e0a2717170a091717082f1f0809270e0a080b,
    0x011f0f17090a172f0a081f0f0817170a09171f09080a1727092f1f090927172f090a0d2f]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos4783 : Checked
    (route true [10, 4, 0, 12, 8, 3, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08090a1f1f1f080a0c0e080d2717092f17091f2f0f090a17170f090a0f27082717090a0c0e0d0809,
    0x082737090e080f170817092f1717090a0e2f0f17081f0b0a171f082f0f1708090a0c0f17082f0f0f,
    0x01171f081727]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5098 : Checked
    (route true [8, 7, 3, 4, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos5518 : Checked
    (route true [6, 11, 5, 0, 3, 1, 9, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1717090b170f081f09091708]) (n := 100)
  decide +kernel

/-- 60 leaves below the indicated path. -/
theorem tilePos5732 : Checked
    (route true [9, 11, 12, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0f0f08170f090a0809170f092f17090f1f090f0f080f0f08090f17080e0d0c08170f1f0808090b,
    0x0a0f0f081717080a0c0f27080f0f0817090a170f0f0809170f0f08090f0f080e0a0c0d080f0f0f08,
    0x010f0f0f080a0f0f08170f090a0c0f0f082f0f090a1717080f0f080f090a171f090e0c0d0f0f0f08]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos5758 : Checked
    (route true [4, 9, 12, 8, 0, 10, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117270927270a091f0f080f17090a1717080f0f090a090b0f1709171f090f0f080f0f080a090b08]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos6025 : Checked
    (route true [12, 4, 3, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x1f080e091727080b37272708082f0b272708370b0c0d082f27091f0b2f371f080e272f080b080a09,
    0x01272f082f2709272f1f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos6059 : Checked
    (route true [9, 4, 12, 10, 7, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x27270b2f17080a0e0d3f1f0b0b272709271f080a2727092f0b271f0b2727090a0e0d2f2f0a0b0908,
    0x01373f0a0f170a1f0b09270b1f27093f0a1727092727080a]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6274 : Checked
    (route true [2, 0, 4, 12, 3, 9, 1, 7, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x010f17081727092f2709090c1f1f090f1709270a171f0b370a0d0c272f1f092f0a0c090b]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos6605 : Checked
    (route true [7, 11, 9, 12, 1, 10, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x010f0f1f09090f27091f2f092f17170a09171f2708090c17171f0a090d0b090a]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6766 : Checked
    (route true [2, 3, 1, 7, 11, 6, 5, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x2f080e0c17170b0f0f080a170f083f0a0e1f1f0b1f1717080b081f2f0b0a1f170a1f170a090e0c0d,
    0x01171f0b3f0a0f0f080f0f080b2f17090a1f1f09]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6808 : Checked
    (route true [10, 8, 0, 11, 5, 9, 1, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x010f17090f17080a0f0f081f0a2f170a3f1f0a0e0d0c271f170a0b17170a2f1f0a0c0d0a]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos6822 : Checked
    (route true [2, 0, 11, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0127171f1f17090b0c0b]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
