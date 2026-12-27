import SPR.N8.Atlas445.Pos052

/-!
# Kernel checks of 690 closed cells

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
theorem tilePos0120 : Checked
    (route true [8, 9, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos0505 : Checked
    (route true [5, 10, 13, 9, 4, 12, 0, 8, 10, 11, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x080b1f27080e080c171f081f1f0b082f170927370b080c0a271f0b0f1f0827270b080c27270b0a09,
    0x011f170b272f0b17370b0e082f270b171f08172f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos0542 : Checked
    (route true [12, 11, 3, 2, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f1708372f0e2f1f2f0a080b172f0b1f08271f1f270b08090b0d171f0f080b0a2f1f0e090c1f08]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos0709 : Checked
    (route true [4, 10, 7, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f0b2f27092f0b171f081f0a1f1f092f0b2727092f0b0d0e0a2f0b171708270937370a0a270b0908,
    0x01172f081f2f0a0a0f1709271717090a0a09]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos0850 : Checked
    (route true [5, 9, 7, 8, 3, 11, 9, 0, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f1708270b171708091f17080a2717080e27270b270a2f1f0b091f0e0c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1180 : Checked
    (route true [7, 4, 2, 1, 5, 0, 4, 2, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5, 4,
      3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos1259 : Checked
    (route true [8, 3, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2727082f27270808272709271f1708270b0e080c09172717081f0c0f0e090e171f2f0809270e0d0c,
    0x012f27082f08]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos1709 : Checked
    (route true [4, 6, 0, 12, 8, 10, 11, 7, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f27370909171f08171f08091f17091f2f081f170909081f2f08372f09080d0b0a]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos2091 : Checked
    (route true [9, 5, 0, 3, 13, 11, 2, 5, 8, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0808090b0e171708270f0e0f0f0908091f172708170f0e08090b1f1708170f080f081f0c090e0c,
    0x011f2f0e1f1f0e0f0f080f0e0817171708080b09170f08171f08091708172717]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos2220 : Checked
    (route true [12, 0, 11, 2, 6, 5, 10, 8, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f08370b090f0f08170f0a0f0f081f0e08090c0b170f170809170f0f08091f172f0b090c0b0a0e,
    0x01170f0f0809170f080b17170b0a170f080f27080f0f080c091f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos2344 : Checked
    (route true [8, 10, 7, 11, 5, 9, 5, 1, 5, 10, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f08]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos2498 : Checked
    (route true [6, 11, 0, 12, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f170827370b170f090a170e09]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2847 : Checked
    (route true [10, 8, 11, 2, 0, 12, 10, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f092f0a2717081f0a0e37171708270a0e371f0a0e0d]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2962 : Checked
    (route true [2, 11, 6, 12, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f17091f0a2f370b270a0b0f1708170a1f1709170a0b09]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2989 : Checked
    (route true [10, 2, 8, 4, 0, 5, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08091f1f0a171f081717080a090c2f2f0a1f170a082727092727090a2f17083f0a080c0e3f1f080d,
    0x0127171f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3010 : Checked
    (route true [3, 6, 2, 4, 7, 12, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170b0a1709081f1f2f08080f2708091727082f270a272f0a0b080f2708090a0d0c080f1f0f090809,
    0x012f17090f0f080f27081f270f09080a0d1f170f0f08]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos3022 : Checked
    (route true [5, 3, 8, 2, 4, 7, 5, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1717080a2f171f080a0e2f171f080a272f0a3f1f1f080a0c0e08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3208 : Checked
    (route true [13, 4, 10, 5, 5, 9, 1, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3290 : Checked
    (route true [5, 9, 7, 1, 4, 3, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f27082f0b2f0d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3488 : Checked
    (route true [12, 9, 1, 7, 5, 9, 12, 10, 4, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5,
      9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos3536 : Checked
    (route true [4, 5, 9, 1, 7, 5, 9, 12, 10, 4, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5,
      5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f17373f0b373f0b0c2f080d170a093f080f173f3f0b2f083f3f0b2f080c0d170a09372f0a080b]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos3554 : Checked
    (route true [4, 5, 9, 1, 7, 5, 9, 12, 10, 11, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5,
      5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f17373f0b373f0b0c2f080d170a093f080f173f3f0b3f3f0b0c2f080d170a0937270a080b]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3677 : Checked
    (route true [5, 10, 11, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f3f2f081717090a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3715 : Checked
    (route true [7, 5, 9, 12, 3, 11, 9, 1, 7, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080d170a093f080b0f173f3f0c2f080d170a093f080f173f3f0c2f080d170a093f080b0c0d170a09,
    0x010f170f173f3f0c2f080d170a093f080f173f3f0c2f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4096 : Checked
    (route true [4, 12, 0, 3, 1, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f0a082f1f0a2f2f08080d3f2f08090b2f1f082f082709271f08270a1f090b0a1f3f09171f090a0e,
    0x01372f0a2f0e271f0a083f270a092f1f1f080a1f1f08]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos4295 : Checked
    (route true [6, 5, 7, 3, 8, 2, 4, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012717081f17080a270c]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4464 : Checked
    (route true [8, 3, 11, 0, 9, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137172f0a1f081f17170f080b0a091f2f2f0f080a090c172f1708091f0c082717080d0a270e]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos4786 : Checked
    (route true [4, 0, 5, 1, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x270a0e080d170f0a171f080f17080a08371f1f080a1f2f0a27370a0e080d0b1717081717080a090a,
    0x011f272708272f08080a17370a09170f0a171f080f17080a083f3f0a1f1f0a1f]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos4876 : Checked
    (route true [2, 4, 0, 5, 8, 3, 6, 11, 12, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a172f090e0d27270a1f170a0e171708171f080a172f090e081f1717090a271f1f080a080d0b09,
    0x0127270a270e37271f080a1f2f0a08171f0a2f08270e0d0b1f1f0a27270a08271717]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos5856 : Checked
    (route true [1, 7, 6, 7, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f270f17090a0c1f0b1f0f0f0a17092f2f1f0b0a0b0c0a]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos6225 : Checked
    (route true [2, 8, 3, 0, 11, 9, 12, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f0a1717092f0a09081f3f0b1f2f090a0e0c272f0b1f2f080a1f2f090e1f271f0a092f17080e0c0d,
    0x010f0f09270a17170b1717090a081f27092717080a0e0f17091f2f080a27]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos6262 : Checked
    (route true [9, 7, 6, 4, 13, 12, 3, 9, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x080a3f270b080c170f08270b2f270b1f2f090a1f1f0b2f0a080c0d170f0a171f081f0b270a0c090b,
    0x1708170a0c09270f17080f2709170a0c090f1f081f0f17080b1717080a0c090d170f0a0f1f09170f,
    0x012f0f0f08170a0c0f0f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6292 : Checked
    (route true [3, 1, 9, 11, 6, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0837271f080d0b09172f270b2f08090c172f27081f081f0c090d370e1f270b1f08170e270c1f0d08,
    0x01271708272f1708270c0a1f0e271f08]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos6596 : Checked
    (route true [8, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0117171f081f271727080b09170d1f272708172f0a2f0c0b2f0d09080a17272f080a0c09170d]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6851 : Checked
    (route true [3, 1, 9, 11, 6, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f080e2f0b0c171f1f08170b091717080e2f1f17083f0b171708170f08082f0b1f17080e0d090c08,
    0x012f0f1708092f0e172708170f08171f08090d17]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos6879 : Checked
    (route true [8, 9, 11, 13, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x012f272708171f080b0a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
