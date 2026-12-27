import SPR.N8.Atlas445.Pos124

/-!
# Kernel checks of 803 closed cells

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

/-- 36 leaves below the indicated path. -/
theorem tilePos0292 : Checked
    (route true [3, 11, 12, 9, 8, 6, 12, 4, 3, 2, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f0b0f1f0f080b0f27270a27080b0c080a092f170c170d2717092f08173f171f09080b0a09270e0e,
    0x011f1727080c2f0b1f1f17090c1f172f0809170f08270e170f081f0e0d0c082f]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos0411 : Checked
    (route true [12, 4, 9, 8, 3, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1717081f0f08270d0c1f0e082f1727081f0e0c1f0f0817170f080b0c2f271f0c090d1f0e080a090e,
    0x272f171f0f08080e090c082f171708270f08170f080b272f092f0b0d0c080a0927171f080c1f1709,
    0x012f1737]) (n := 100)
  decide +kernel

/-- 52 leaves below the indicated path. -/
theorem tilePos0746 : Checked
    (route true [2, 5, 1, 11, 0, 1, 0, 5, 1, 3, 1, 5, 0, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f0f0f17090f0f0f0f090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0d090c080a0d08090c,
    0x080c0a0d09080f0f0f0f0f0f0f0f09090f0f0f09090a0d0f0f0f0f09090d0c080f0f0f0f0f09090d,
    0x010f0f0f0f2f090f0f090f0f0f0f0f09090f0f0f09090a0d]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos0966 : Checked
    (route true [4, 12, 10, 9, 13, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0117371f090b170a271f09272f09271f08271f1708090d082f1f080a271f081f090f0a090b0e]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos0972 : Checked
    (route true [12, 7, 4, 3, 7, 1, 2, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0117170f17090a0b271f092f090a]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos0993 : Checked
    (route true [3, 8, 9, 0, 4, 5, 3, 7, 8, 9, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x170f0a270b1f1f0827092f0a37170a0b0d170f0a2f0b271f08270a2f2f090b1717092f0b080d0e0c,
    0x0127270b3f0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1170 : Checked
    (route true [12, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1207 : Checked
    (route true [7, 4, 9, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos1287 : Checked
    (route true [0, 2, 10, 1, 4, 13, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f371f0b2f0817270809271f080d0e0b2f2717080b2f090a2f1708270a2f1709090c2f08271f090d,
    0x012f2717082f090e2f0d]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos1977 : Checked
    (route true [4, 5, 0, 8, 2, 6, 10, 12, 4, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f1f08091717083f090a370c271727090837272709080a0b]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos2179 : Checked
    (route true [3, 8, 4, 5, 7, 2, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0e080b0a272f090c0d0e08271709171f08170f082709270c17170827091717080a270c0d0e080a,
    0x17090f1708270a1f092f0b2727170908171717081f09080b372f0f0e1f170e0b081f171708081717,
    0x0117]) (n := 100)
  decide +kernel

/-- 49 leaves below the indicated path. -/
theorem tilePos2299 : Checked
    (route true [11, 12, 0, 8, 6, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f08090a1717090b0f0f080f0f08091717090b0e0d0c08171f080f17080f092f0b08090a1717090b,
    0x0f1708170908370b0f0f080f0f081f090a0f17080b1717090f17080b0e0f0f081f09170f0f09080f,
    0x010f170837090f0f08090f17081709170b1f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2578 : Checked
    (route true [10, 0, 9, 13, 11, 3, 5, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f091f17080a1f1f1f08092f17080a2f0e0c37270a370e0d]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos2724 : Checked
    (route true [9, 11, 6, 5, 3, 8, 9, 11, 0, 12, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x081f0c0e092f1f081f0e172f08370a090d0b172709170e1f17090f0f080e1f17081f0e27080d0b08,
    0x012f1f08172f081f0e092f2f1f09090d3f270a370e371f0a0f0f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos3157 : Checked
    (route true [13, 5, 3, 8, 11, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0a27171f090a0b1f1f0a17170a081f370a1717081f1f080a0c1f1f0f080a081f2f0a0d0b090a0c,
    0x010f2f0a0f170a0f270a0b0f170a0d1f1f0a1f0f0f080a0b090a270f270a091f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3166 : Checked
    (route true [10, 8, 4, 0, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08271708091f17090c0d27271708090e1f0f08170a1f090a2f1f0a1f091f0f090a1f0f09170a0d08,
    0x012717081f17080a1f1708091717091f090c271f0a2f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3322 : Checked
    (route true [2, 12, 10, 4, 9, 1, 7, 6, 11, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7,
      4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos3510 : Checked
    (route true [0, 10, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127272f082f0d2f0a270a09]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos3736 : Checked
    (route true [4, 9, 1, 7, 3, 4, 1, 9, 1, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x083f2f08370b2f080c0d170a0937080d170a3f2f080d170f173f0d170a2f08092f080d170a370d0b,
    0x01170f173f2f08370b2f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4040 : Checked
    (route true [8, 7, 3, 11, 1, 9, 7, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos4084 : Checked
    (route true [6, 8, 2, 4, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01372f0a]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4145 : Checked
    (route true [2, 11, 12, 7, 10, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0e0d37270a080b2f27091f0f080a0f0f081f080f0f080a271f083f0a1f170a080d0b091727090e,
    0x01371f0a2708272f092717080a3f1f0a371f0a0c]) (n := 100)
  decide +kernel

/-- 49 leaves below the indicated path. -/
theorem tilePos4198 : Checked
    (route true [4, 13, 12, 10, 1, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17170a0b09081717091f170a0b0f0f09171f080a0927170a1f1709370a0b270f09170f090a09080a,
    0x0f0f0a0f0f0a0b091f17091f27080a170f090f1f080a371717080a171f091717090a0c0d0b1f170a,
    0x011f1f091f170a0b2f170a371727080a0b0d]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos4261 : Checked
    (route true [11, 13, 12, 1, 10, 0, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013717091f170a270b2709272708271f0b0a0f170a09080a]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos4657 : Checked
    (route true [10, 8, 2, 11, 0, 12, 3, 8, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171708270a1f1f091f27080e082f1f092f1f0a082727081f1708082f0c0e0d]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4779 : Checked
    (route true [12, 8, 10, 4, 0, 5, 8, 3, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x082f090a1f27092f0b0e171f08371f09171f080b0a2f1f1717080a090c271f1717080a09370c0e08,
    0x0127171f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5258 : Checked
    (route true [0, 3, 11, 1, 9, 7, 3, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f2f081f0a092f0a]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos5358 : Checked
    (route true [11, 12, 0, 3, 8, 2, 4, 5, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f0817170809272f0b2f090a2f27081f27090a0e]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos5516 : Checked
    (route true [10, 8, 2, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012727170a092f171f082f08270e09172f090a0d]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos5835 : Checked
    (route true [11, 9, 12, 10, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a080f0f080f0f0a0a170f0f080a0f0f0f080a0f0f080f0f080a0a0c080d0f0f080f1f080a090b0e,
    0x1f0a0f0f0f080a0b271709170f0a080f0f0a0f0f0a080a0f0f080f0f080a090f0f0f080a0f0f0f08,
    0x011f]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos5842 : Checked
    (route true [11, 3, 8, 0, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0f080f17090a0c0f0f080f0f090a270f0f080f08170f080f0917080a0c0e0d]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5894 : Checked
    (route true [0, 10, 1, 2, 11, 6, 5, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x2708092f08273f2f270808090b271708271f080b0a170e0c2f2727081f0a092f2717080b0c170e0d,
    0x013f272f08271f08080927272f08090b2717083f0b0a1f17080e1727]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6102 : Checked
    (route true [12, 6, 2, 0, 10, 4, 13, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0e091f171708080b1717170809170f1708090b0a0f0f0b1717081737080b092f370b271708080a0c,
    0x01170f080f0f080f0f080f0f0808]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos6363 : Checked
    (route true [6, 4, 12, 0, 3, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f272f0a09]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6392 : Checked
    (route true [12, 7, 3, 1, 9, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0908090d1f0b1f1f082f080e1f2f091f1708081f27081f27092f2708080d171f080b093f1f080e0c,
    0x01371717080917170827083f2727]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos6943 : Checked
    (route true [0, 2, 6, 4, 5, 3, 0, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f080b0a170f0f080a0e0f0f0f0809170b0f0f081f0f080b0f0f0a080a1f0f080f27090a0e0d0c0b,
    0x0f0a0f0f0f08090f0f080a17170f0a090f0f090a170f0a0e0d0c0f0f081717090a0f0f0f0809170f,
    0x010f0f08]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
