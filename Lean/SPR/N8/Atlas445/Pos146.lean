import SPR.N8.Atlas445.Pos140

/-!
# Kernel checks of 761 closed cells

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
theorem tilePos0045 : Checked
    (route true [12, 1, 0, 11, 2, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos0314 : Checked
    (route true [9, 12, 13, 1, 7, 10, 5, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x17090b270c0e2717370e0b0a2f2f1f27080e0b2f1f0c0a0d08272f0b090b27271717080827090b0c,
    0x012f272708082f09272f0b1f172f080b27091f2f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos0341 : Checked
    (route true [4, 13, 5, 9, 8, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f0e170d2f37170e08170f0f08170d09170e08271f09172f090e1f0f1717080b091f0e080a270c09,
    0x0137]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos0557 : Checked
    (route true [3, 11, 13, 5, 2, 8, 3, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0137371f1727170f080c090e170f081f0f170f080b0e0c0a0809]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos1037 : Checked
    (route true [4, 7, 3, 1, 2, 12, 11, 7, 2, 1, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x3f0d0f080b2717270a171f090c270d2f0b0f080b0917271f0c1f0c172f09170b0f082f0d090b0a0d,
    0x012727270f080b272f0a270b0f08090b170f2709270c3f170b0f08090b0a1727270b17170b0c]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos1087 : Checked
    (route true [2, 7, 6, 7, 11, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0c0b2f0f17170a0f0f17170f0a0a0c0b0a1f370a0f0f1f0f0a17170f0a0a090c0b0a0d0f080c0b09,
    0x0137170f0f1f0a0b1727090a270f0a081f0f0f3f0a0c0b1f0f0a081f0f0f270f080c0f080b090a0d]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos1425 : Checked
    (route true [9, 12, 8, 10, 13, 11, 0, 12, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f080f0e1717081f0e0d0f0f080f0e080b09171717090927080e1f2717081f081f0e2f0c091f0e0c,
    0x012f0f082f0d1f0e170f080f0e0f0f080f0e0a170f08270c270e0d0f0f090f0e080f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos1440 : Checked
    (route true [5, 1, 7, 3, 11, 2, 13, 5, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0137372f0b08272f080c2f2f1f09081727090c0a173709170c0e]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos1452 : Checked
    (route true [2, 12, 0, 3, 11, 13, 2, 12, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f170e1f170e09170f0e080b1717090f08270f08170f0e09170f08080b0c171709170e1f082f0c0e,
    0x011f0f0e0f0f0e090f0f0808]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1758 : Checked
    (route true [11, 6, 0, 12, 8, 10, 11, 7, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f0f0f09270c080e1f170f091f0b081f1709370c0e0d1f0f09090817271f0f1f080c0e082f090b0a,
    0x011f0f1f080e1f091f0f091f0f0f090c]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos1939 : Checked
    (route true [6, 4, 5, 0, 8, 2, 10, 11, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f082727090a1f0e272f0937272709080a270e0b]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2014 : Checked
    (route true [12, 8, 7, 2, 10, 1, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0117171708080f0f080a170f0f08080b0f17083f0a1f0f080f0a08171708170f080f0e080b0c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos2044 : Checked
    (route true [0, 3, 9, 13, 11, 5, 0, 2, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos2680 : Checked
    (route true [9, 13, 4, 7, 12, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f092f1f27080a270e081f1f1727080a08091727082f27091727090c370e081727170908090b]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3064 : Checked
    (route true [11, 6, 12, 3, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170f080a08371717270f09080c0a1f17082f2f171f08090c0a080e170f17081f1f1708080e0d0b09,
    0x011717082f17170f0817080c0a0e1f17080b0f2f0a17]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos3136 : Checked
    (route true [7, 12, 3, 1, 4, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f090c3f270a271709171f08270a082f1f0a1f27082f0a080d0b171f08370a0917170827090c0a,
    0x011f370a3f1f1f09080b3f1f17090a09]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3359 : Checked
    (route true [3, 4, 9, 1, 7, 10, 11, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f173f0d170a093f080f172f0d2f080937080b0c0d170a090f3709080d170a173f270d2f08090d,
    0x01170f170f173f0d170a093f080f172f0d2f08093708]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3404 : Checked
    (route true [0, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f2f3708093f0a]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3466 : Checked
    (route true [8, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f270927080a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3549 : Checked
    (route true [12, 9, 12, 3, 11, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7,
      4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos3728 : Checked
    (route true [10, 11, 9, 1, 7, 10, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d170a2f08092f080f17370d170a2f080937080b0c0d170a09370f0a080d170a0f3f092f082f0d0d,
    0x01170f170f172f0d170a2f08092f080f17370d170a2f080937080b0f172f]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos4390 : Checked
    (route true [9, 13, 5, 11, 7, 8, 10, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012717081f08171f1f080a091f1708171708090b]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4577 : Checked
    (route true [0, 2, 4, 7, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c0e2f37092f0c370a0d1f2f081f1f081f0b3f0a2f27091f0a0d0e0b271f082f0b1f0a2f170b0b09,
    0x012f270b170a373f093f0a3f1f0a]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos4639 : Checked
    (route true [9, 11, 5, 0, 3, 1, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f270a0f1f08170a172f08370a0e082f3f0a1f2f08170a1f17093f0a0e080d0b2f1f0a2f170a0b09,
    0x01171708270a0f17081f0a2f1f090e081717081f0a1717081f0a0e1f27082f0a371f0a0e080d]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos4883 : Checked
    (route true [11, 0, 12, 8, 3, 6, 11, 12, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0a0f17080f0f080a0e170f0a27270a08272f091f1f0a080e0d0b17170a1f2f0a2f0f090a08090a,
    0x012f1717080f0f08090a1727080f1708090b1717080f0f080a0f0f080f0f080a271f0a0e0d0f0f08]) (n := 100)
  decide +kernel

/-- 49 leaves below the indicated path. -/
theorem tilePos4885 : Checked
    (route true [1, 10, 6, 11, 12, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0e17170a1f2f0a170f0a090e0c0f0f080f0f080a0f0f0a091f2708271f080a17170a090c080d0a,
    0x27090a0d170f0a170f0a0f0f08090c0f1f08270a171f082f0a171708090c080f0f0a0f0f09170f09,
    0x010f0f0f090a1f0f17080f090a080f2f1709]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4905 : Checked
    (route true [11, 7, 5, 10, 1, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080c170f1f090f0f0f09090c2f0b0f0f090f0f0f09090c080f0a2f0b090f0a092f170827081f0d0a,
    0x01270f0f0a0f0f091f0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5087 : Checked
    (route true [8, 9, 1, 7, 3, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5177 : Checked
    (route true [8, 7, 11, 10, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5282 : Checked
    (route true [0, 3, 11, 9, 1, 7, 3, 11, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x010f272f08092f0a]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos5397 : Checked
    (route true [2, 4, 5, 5, 3, 1, 7, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x270827081f27082708171f080a0c3737370a0c2f0809271f092f081f0b0b1f2f1f0b37092f080d08,
    0x012f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos5721 : Checked
    (route true [1, 10, 9, 11, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f27080a170f090f17080f090a0c170f090f17080f090a17270817092f270a1f0e37090a0c0d08,
    0x010f0f08170f0f080a0a0f0f0f090a0f0f080f17080f090a2f0f0f090a0e0c0d]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos5781 : Checked
    (route true [0, 10, 8, 6, 2, 4, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f081f27081f1709080b09170f080f1708090c0f0f080f0f08270a0b3f37170a0b091f27090c0a0d,
    0x080a0f0f080f0f080a091717090c271708171708090f0f090c0a271f080f0f08170a171f080e0b1f,
    0x010f0f080f0f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos6011 : Checked
    (route true [3, 1, 2, 12, 4, 0, 6, 1, 9, 11, 5, 3, 8]) := by
  apply checked (s := stream [
    0x010f1f0a]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6321 : Checked
    (route true [2, 11, 1, 5, 3, 7, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0117272708370a092737090b172f0937270a092f1f080d272717080e2f0d2f170a090b08]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos6617 : Checked
    (route true [11, 12, 7, 10, 1, 2, 4, 6, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f27082f1f0a0b371f1f090b08372f27080b0a1f170a0e]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
