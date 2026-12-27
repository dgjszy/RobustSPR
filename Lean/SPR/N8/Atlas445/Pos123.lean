import SPR.N8.Atlas445.Pos117

/-!
# Kernel checks of 755 closed cells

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
theorem tilePos0089 : Checked
    (route true [9, 11, 5, 1, 0, 9, 4, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3,
      1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0235 : Checked
    (route true [8, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos0724 : Checked
    (route true [11, 0, 8, 10, 11, 0, 12, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x090e1f2f17090e0b0f0f08170a0f0f08090f1f080f0f08090e1f0f0b27090b0d1f1f082f2f0b0b0a,
    0x010f0f0a17090f0f081f]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos0780 : Checked
    (route true [1, 4, 6, 12, 9, 3, 8, 4, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0f0e0a2f0f080f0e1f0c170a08271709270a2f17092f0a083f0c273709170c082f0f080a2f0e0d0b,
    0x01170f080f0817170917080d270a1f0e1f1f1f080b1f0a370f0e170a08170f080e3f1f090c3f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0883 : Checked
    (route true [0, 12, 8, 3, 4, 9, 0, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x080b2f2f080a1f171f080b1f2f080a09272f090c1f27090e1f17083709170f080a2f17080c3f0e0a,
    0x01271f27]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1012 : Checked
    (route true [6, 12, 9, 3, 8, 7, 0, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x3717170809270e1f08270a27271f080c0f0a090b270f08082f17081f2f092f1709170a090b27080c,
    0x012f1f09]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos1045 : Checked
    (route true [13, 5, 4, 9, 1, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0117170a1709170a]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos1245 : Checked
    (route true [8, 3, 4, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x17270a1f17080c09172717080b0e2f2708170e0d08090f1f0f08090c171f1708170e09170c0d1f0e,
    0x01271f082f2f091f2708170c0e3f2f0e0d27]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos1521 : Checked
    (route true [11, 5, 0, 8, 9, 3, 13, 4, 12, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01173f081f0a170b27270f0e1f0b1f09081717170808171f0f0e080b0a0e]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1844 : Checked
    (route true [2, 6, 4, 12, 0, 10, 1, 9, 5, 6, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090d2f2f0e2f271f0a0e092727082f270a090d0b271f08370a2f1f081f1708270a0c3f2f0a0d0b08,
    0x0137270a171f081f0a092f27082f1f0a]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos1924 : Checked
    (route true [4, 13, 5, 0, 8, 2, 10, 4, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f171708091f3f092f171f09080a0b]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos2267 : Checked
    (route true [5, 0, 2, 10, 1, 4, 13, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f090b0a0f0f080f080f0a0f170e0f0a0b091f0f081f1f1f0909270f080a0b37170e170a0917080c,
    0x0f1708090e0d0f0f081f27091f080f0f080f08170f0f0f08080917170f08090a0c0d0e0b270f081f,
    0x01170f1708090f0f0817]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos2766 : Checked
    (route true [5, 3, 0, 9, 11, 6, 12, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b271f17080b080a17272708091737090a0c273f2f0a1f1f080e091f27272f080b090a2f270a0c0e,
    0x01271f1f0909271f083f1f0a090b271f0a271f083f0a0b08171709272709]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos2810 : Checked
    (route true [4, 6, 5, 3, 2, 8, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01371f270837170e08272708270e0a09]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos3074 : Checked
    (route true [9, 11, 6, 5, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f172f0a17170827081f17080b2f0d090a]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3266 : Checked
    (route true [13, 4, 3, 7, 5, 5, 2, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f09]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos3354 : Checked
    (route true [4, 9, 1, 7, 3, 11, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f083f27080b0c0d170a093f080d170a3f270d2f080d170f173f0d2f08170a092f080d170a370d0b,
    0x01170f17172f0d2f082f08172f0d0b172f0d2f08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3356 : Checked
    (route true [8, 7, 3, 11, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3534 : Checked
    (route true [0, 5, 9, 12, 10, 4, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6,
      7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f3f09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3645 : Checked
    (route true [13, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3795 : Checked
    (route true [2, 12, 3, 4, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4398 : Checked
    (route true [10, 8, 0, 2, 4, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2708093f37090e0a172f082f270a0937271f0a090e1717080c2f171f09091f270f08090e2f0c0a0d,
    0x01272f09271f09091f27091f1f09090e172f0817]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4402 : Checked
    (route true [5, 10, 1, 0, 9, 4, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f091717090a171f081717080a09082f171709090c271f0a1708170f08370a091f270f08090c0e0a,
    0x013f2f093f0b270f08271708090e2f270a17170a0917]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos4506 : Checked
    (route true [5, 1, 3, 0, 11, 7, 9, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0a09080a0c1f0f090f0f080f0f080a0f0f08090a171f17090a1f0f081f0f080a1f1f0a090a0c0e,
    0x01170f090f17080f1f080a0f1708090a173f17090a372f0a0f0f0a091717091717090a17]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4604 : Checked
    (route true [10, 8, 0, 9, 11, 7, 12, 10, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f0a2727081f27080a0c37270a171f090f17090a0c0e2f1f17080a0d]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos5075 : Checked
    (route true [4, 3, 9, 1, 7, 4, 10, 1, 9, 1, 7, 3, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0937080f3f2f080937080c3f2f082f083f2f082f080c0b0d170a093f080d170a372f082f0d2f080d,
    0x01170f170f3f2f08]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos5138 : Checked
    (route true [11, 10, 9, 1, 7, 4, 10, 1, 9, 7, 1, 3, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09170a090c0f0f0f09170a090f0f0f09170a090c0b0d2f08170a093f080d170a173f092f0d2f080d,
    0x01170f170f0f0f09170a090f0f0f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos5340 : Checked
    (route true [11, 10, 9, 1, 7, 3, 11, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x010f0f3709170f27170a0927080f37170a092f080b2f080d0c170a170a370d090f1f2f08091f0a08]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos5404 : Checked
    (route true [7, 9, 5, 4, 10, 1, 7, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0927371f08090c0a0b272f0a2f17082f2f090a0c2f270827082727082708271f081f080a0c0b090d,
    0x01273f2f082f1727080c0a2f1f081f370937080c2f2f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos5770 : Checked
    (route true [4, 2, 12, 8, 7, 10, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f09270a0f1708170a0f1708170a090b171709270a0f0f092f0a0f0f09270a090b08]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos5987 : Checked
    (route true [4, 5, 7, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x011f1f1f2f09270d08090f1f0927172f08270b1f0c270d09081f27090b0a]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos6057 : Checked
    (route true [7, 9, 11, 5, 10, 7, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0117370a2717270a0a091f0b170b]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6445 : Checked
    (route true [2, 4, 6, 5, 10, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01171f2f09091f1f0a171708270a271f080e09271f1708270a1f0e090d0b273f2f0a0b08]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6500 : Checked
    (route true [4, 13, 5, 10, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a172f081717090a0b1f1f0a2f170827270a0a0f2f090c0b082f3f27171f080a0b092f0c0d0e0a09,
    0x010f1f0a1f2f173f0b0e0a1f170a27370a0b1f1f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6506 : Checked
    (route true [0, 2, 11, 6, 12, 10, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f09170f0a0b3f17170a0b0e0f1709270f080b170f0a170f080f0f080a0b0c271708272f0a0b0e0d,
    0x010f]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos6864 : Checked
    (route true [12, 3, 0, 2, 11, 13, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x170f0a091f17080b0f0f0a1717080b0817171f0809270f08170f0a090b170f08170f0a0b080a0c0e,
    0x0f0a1f0b0f0f0f080f0b0917370f0b090a0c170f0f0809170b1f0f080f0f090b0f2709080a0f0f08,
    0x010f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
