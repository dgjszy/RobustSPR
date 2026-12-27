import SPR.N8.Atlas445.Pos119

/-!
# Kernel checks of 752 closed cells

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
theorem tilePos0104 : Checked
    (route true [9, 4, 5, 1, 0, 2, 4, 5, 0, 1, 9, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0276 : Checked
    (route true [12, 0, 1, 1, 0, 1, 5, 9, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos0615 : Checked
    (route true [6, 3, 5, 9, 8, 10, 6, 12, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x013f2f2709092708]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos0956 : Checked
    (route true [10, 6, 4, 12, 3, 9, 13, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x090b0c1f17081f0a1f1708170a092717080c0d082f1f1f08081f0a0a1f1f081f1f08082709170a09,
    0x011f170a17170a092f171f0909171f09170f090a081727080c0d271f08370a271f1f080b092f2727]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1126 : Checked
    (route true [8, 11, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos1182 : Checked
    (route true [9, 5, 0, 1, 11, 2, 1, 5, 0, 4, 2, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1,
      0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x010f0f0f0f0f09090f0f0f09090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos1279 : Checked
    (route true [3, 1, 9, 13, 4, 12, 8, 10, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01372f0e272f091f0e0c1f1f08270e0d2f17082f0e1f17082f0b170e0c2f0d08]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos1465 : Checked
    (route true [12, 0, 10, 1, 11, 13, 9, 12, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f080c092f27080e1f1f08171f082f0a271f091f1708270e080b091f1f081f080c3717081f0c0e0a,
    0x011f2f1f272f080a081f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1535 : Checked
    (route true [5, 8, 10, 13, 4, 5, 0, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x372f0b17080a1f2717080a1f080e3f27082f27091f0f081f09270d0b270f08080a1f270a2f080e0c,
    0x011f1708]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos2064 : Checked
    (route true [3, 9, 13, 11, 12, 7, 2, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x170f08080a0e17271f092709080f171708080f0f08090a0f0f081f091f17080a0e0c0d1f0f090908,
    0x08270a080e0f1708271f092709080f0f081f090e0c0f17080f0f0a170b2709080f0f081f0b1f0927,
    0x010f0f090f09170f0f09170b08171727]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2159 : Checked
    (route true [6, 2, 4, 12, 8, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f17081f1f080b271f09270f08080f1f082f17090c2f0f081f170f08090c080b09]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2234 : Checked
    (route true [13, 12, 10, 8, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f27171f08080f0f080f1f08090f0f080f17081f0b090c0a0e]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos2794 : Checked
    (route true [3, 13, 2, 11, 7, 5, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x082f09372f2f0b08171f08090a1f27082f1f2f08090e0c081f1f082f0937272f080a2727090c080d,
    0x01171f082f0c2709171f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos3020 : Checked
    (route true [9, 11, 0, 5, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272708270b272f0f270837080e0a2f0d09]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos3051 : Checked
    (route true [7, 12, 10, 1, 4, 6, 5, 3, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08171f082f090d0b0a0c1f2f081f2708171f08091f2f080f1708090b0a2f2f08271f2f08090a0c0e,
    0x01371f3f083f090a2f2f091f0f09271f09083f37090d172f08371709]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos3191 : Checked
    (route true [1, 0, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f0917093f0f090a]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos3302 : Checked
    (route true [0, 6, 4, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f2f2f082f0d092f0a]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3552 : Checked
    (route true [0, 5, 9, 12, 10, 11, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6,
      7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f3f09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3856 : Checked
    (route true [2, 1, 1, 9, 4, 10, 0, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3913 : Checked
    (route true [8, 3, 1, 9, 4, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4488 : Checked
    (route true [5, 3, 9, 8, 0, 11, 7, 2, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a0908372f0f08091f2f090a0e17270927170a091f170a171709270a090817170a2f1f0a090e0c,
    0x012f1f0a1717091f0a091727091727080a271709171f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4583 : Checked
    (route true [7, 9, 4, 7, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a1f2f080c0d272f1f1f090a0d0b1f270a2f0b2f2f0a2f1f0a0a172f09171f090a0c0d273f0a0b09,
    0x0127270a2f0b27270a0c172f09172709]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4706 : Checked
    (route true [5, 3, 1, 9, 4, 0, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x082f0a1f27082709171f081f0b0a0c2f3f0b171f08270b0a1f1f081f1f08091f1f0837090a0c0e08,
    0x01371f092f0b1727]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos4708 : Checked
    (route true [5, 10, 1, 9, 4, 0, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c0e2f270a1f27080a272f082f091f1f081f090a0c1f270827092f3f0b0a1727092f27080a0c0e08,
    0x01171f08270a1717081f0b2f0f090a0c2f1f0a171f080a1f27091717090a]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5315 : Checked
    (route true [11, 9, 1, 7, 3, 4, 9, 1, 7, 3, 4, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080d170a3f0d170f17172f0d172f0d0c3f27083f27080c0b2f080d170a0937080d170a3f27080d0b,
    0x01170f17172f0d172f0d0c27080d170a092f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5409 : Checked
    (route true [12, 4, 3, 8, 7, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f27270a0a]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos5410 : Checked
    (route true [11, 3, 8, 7, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f271f2f0a27370a092f27080b3f2f0908272f1f08091f170827080b2f27093f0b080a0d0d]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos5467 : Checked
    (route true [11, 10, 8, 6, 2, 5, 4, 3, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f0a1f091f170a0a271f0827092f27080a082f17082717080a271f09080d]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos5910 : Checked
    (route true [5, 1, 9, 6, 10, 11, 13, 5, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01272f1f2709172f090c080e170b2f272f1f0a170b090e2f1f27082f082f1f080a090c2f0b08]) (n := 100)
  decide +kernel

/-- 52 leaves below the indicated path. -/
theorem tilePos6097 : Checked
    (route true [0, 10, 1, 9, 11, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x170b0c081f1709170b0f0f08170b1f0f08270b0c080d090a1f1717082f17170808270e0a090e0d0c,
    0x090d170f0f081717091f170b080a09172717170808090e172f081f0f0b0f0f08170b170f0b0f0f08,
    0x011f2f170f0b0f0f080e0a093f170f1708170b0a37170b0e]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos6111 : Checked
    (route true [3, 1, 2, 4, 6, 12, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x01271f27090837271f1f1708081f0b0a2f3f080e0908]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos6207 : Checked
    (route true [5, 1, 3, 0, 11, 9, 5, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01272f170a3f0b091727090c2f170f080b2f0c0e172709270c0a]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6515 : Checked
    (route true [5, 0, 2, 11, 5, 10, 7, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x080a0b1f1f0a0f2709172f090a0b0c2f17170a092f27082727090a0b172f092f1f270a090b0c0e09,
    0x012f1f17270a0b2f0c09372f0a371f27]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6777 : Checked
    (route true [10, 9, 0, 11, 13, 5, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x080f0a2f0f08170a2f080c0e171f09170a0f0f0f08093f0a17171708090f0f090a170f0a080c0e0d,
    0x011f0f0a1f080f0f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6911 : Checked
    (route true [9, 4, 5, 1, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x1708170b1f1f082f0b0837171f090a171f08171f090a1727093f171f08090a0d081f1f2709080b09,
    0x0117]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6916 : Checked
    (route true [5, 3, 8, 0, 2, 11, 5, 1, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x080b0a0e27270f0b09172708170b0f1f090f1f090b080a271708170b2717082f0b172f09080a0e0c,
    0x010f1709171f090a0f27080b371f081f1f09170f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
