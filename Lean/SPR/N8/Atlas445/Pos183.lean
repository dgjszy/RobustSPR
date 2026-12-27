import SPR.N8.Atlas445.Pos177

/-!
# Kernel checks of 727 closed cells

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
theorem tilePos0268 : Checked
    (route true [12, 0, 1, 2, 4, 5, 0, 1, 5, 0, 1, 1, 0, 1, 5, 9, 11, 3, 1, 0, 5, 4, 3, 2, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0294 : Checked
    (route true [13, 12, 4, 3, 2, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x08081f170817082f0c1f171f17080b090d37170b090c3f0a0f272f0f0b080c1709170a0b270f0b08,
    0x0127170f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos0513 : Checked
    (route true [11, 12, 10, 7, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x272f2f081f2f0917270a090a08170b2f37081f0b37270a2f0b0a27170f080a2f2f0a0a09080e270b,
    0x013f1f2f08170b0c37092f0f0b0a]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos0599 : Checked
    (route true [11, 5, 9, 8, 6, 10, 13, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f0b171f090c0d0e081f17080a092f1f170808170a170b171708271f0f08080f0f080b0c1f0a090b,
    0x1708272717080b270f0f080b1f170f080b0c0d0e2727090a270f1f08270f0a0b0e271f170f080b17,
    0x012f]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos0617 : Checked
    (route true [11, 13, 3, 5, 9, 8, 10, 6, 12, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x27080b090d0a170f081f271f08090b172f090a17270917170f08092f0f080e0b171717090b0a0d08,
    0x0f17081f0f090b091f171f0b091f17091f0f27080e0b090d173709170f17080b091f2717080b2717,
    0x01171f0b]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos0759 : Checked
    (route true [1, 10, 12, 4, 9, 8, 5, 0, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0117370b270f0f080b372f0b0d272f0f080b080c0f1f0b0a]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos0952 : Checked
    (route true [2, 3, 6, 4, 12, 3, 9, 13, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01373f2f0b081709]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1056 : Checked
    (route true [2, 3, 8, 0, 4, 5, 9, 8, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1f1f0909172f0a171709081f1f090c0e1717091717090a2717080f0f090a2f2f090837370a0c0e0d,
    0x012f2709]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1172 : Checked
    (route true [8, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos1346 : Checked
    (route true [5, 0, 1, 13, 11, 12, 8, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b1f0e090a0e1f2f2f092f170c0809170f08270b2717081f0c2f1f0f08080b090a2f2f0b1f080e0c,
    0x011f272f2717080c08092f1f27080c1f2709081717080b0a171f082f0c2708271708170f08170f08]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1603 : Checked
    (route true [3, 1, 13, 9, 11, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f1f08080f1727080d1f3708272f171f080e090d080c]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos1630 : Checked
    (route true [11, 12, 0, 10, 1, 13, 9, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011717081727080e172f08171f0f0a080f17080b0937371f0a2f1f0e0b090e0a]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos1693 : Checked
    (route true [5, 6, 3, 8, 11, 0, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f081f0d1717081717081f080e270b09271f270827270a08370c1f1f17080e0b090c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1866 : Checked
    (route true [3, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos2106 : Checked
    (route true [4, 2, 12, 8, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f1f080b171f081f08271f1f09081f27080e1f37170809080b09]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos2115 : Checked
    (route true [11, 1, 3, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f27081709170b0f0f080f0e1f0b170f081f0e1f0f0e270b17080a0d08]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos2350 : Checked
    (route true [12, 4, 0, 8, 5, 10, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1709271727081f2f17092f0e1f0b0a2f1f091f092f2f270b2709082f0b0a0d0c08173f08090e270b,
    0x011f1f1f2f170b0a0c08]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos2652 : Checked
    (route true [0, 2, 13, 11, 0, 5, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f0f0a27170a0b1f083f0d]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos2668 : Checked
    (route true [0, 3, 1, 13, 9, 4, 0, 12, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0f0f090e17080c1f2f0f090a0f08270f0f090a0e1f27091f1f0a0f0f08090f080a1f1f0a0e0c0d,
    0x010f0f0e0f0e0f081f0f081709170f080f09]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos2677 : Checked
    (route true [6, 4, 7, 12, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f171f08091f1f08171f0809270e0a]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos2883 : Checked
    (route true [5, 3, 8, 9, 4, 7, 5, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17091f27080a0e0c37273f080c2f0a1f2708171f080a17270827171f08080b1f27081f090a0c0e08,
    0x013f270a171f08170a3f]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos3015 : Checked
    (route true [1, 2, 4, 0, 5, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08172f080a171f2f08082709272f0f09080a0c2f17081f0a2f2f0a270f080a0c1708082f370a0d0b,
    0x01271f0a171f080a2f271709083f17090a0c2f17092f0a0f08082f2f0a0d1f1f0f09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3222 : Checked
    (route true [12, 7, 4, 5, 5, 3, 9, 8, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos4019 : Checked
    (route true [8, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271708]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos4106 : Checked
    (route true [4, 5, 7, 10, 1, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0827092f080d1f1f092f170a0b2f0e1f1f09083f1f0b1f0809271f081f0927080d0a0f1f091f0a0e,
    0x012f27092717082717080a0b272709081f17091f1f0a0b3f08092f1f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos4178 : Checked
    (route true [12, 1, 10, 0, 9, 4, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a27370a0b0908170f1709090c0a272f0f08270b09272f0a1717092f17080a3708090f2f090c0a0e,
    0x010f1f0a1f2709270b090f1f090c371f2f0909172f092f1f09090b0f1f09171f090a2727]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4237 : Checked
    (route true [9, 4, 5, 10, 1, 7, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c0d0b09172f09172f091f2f080a0b1f37091f2f080a171f2f092f082f0c0d1f37091f0c0a0b0908,
    0x01171f09270a0f1f091f0a271f1f2f08092f0a27]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos4387 : Checked
    (route true [6, 5, 11, 7, 8, 10, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f27091f2f0f08090a1f0e]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4670 : Checked
    (route true [8, 6, 11, 9, 5, 3, 13, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x370a0d3f0c08272f092f0b272f091f0c0f1708270b2f0c0a271f1f08092727090a1f17080c0d080b,
    0x013f2f0a17171708091727090a37]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos4672 : Checked
    (route true [2, 12, 3, 13, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127170b172f081f0a2f1f0b170a0b172f08270b090e271f27092f2709090e0c]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4775 : Checked
    (route true [1, 3, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f1708170b0a17090c2727370a17090a1727081f091f1f0a2f3f0a08173f080b172f08090a0c0d08,
    0x013717090f1f0817]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4845 : Checked
    (route true [9, 8, 6, 4, 12, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a091727082f1f0a090d37270a1f17083f0a091f3f090c17170a2717081f0f080a092f0c0d080b,
    0x010f1f09172f09081f0c17170a1f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos6227 : Checked
    (route true [12, 9, 8, 3, 0, 11, 9, 12, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x370a0b0e17170a271f0a09271727090b171f0917170a0b09081f0f082f0a1f2f092f1708080b0e0c,
    0x011727090f17090a371727090b171f092727090b0908170f081f0a1f0f08]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos6406 : Checked
    (route true [5, 3, 1, 7, 2, 4, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011727081f2f091f270827370a0b2f0c0809272f270a091f2f093f372f0a1f0c0b09080a172f090c]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6430 : Checked
    (route true [12, 7, 9, 11, 6, 5, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f0f0a1f170b1727080a0c2f17090f0f080a2f0f1708091717090a0c0e092f27172708090e2f0b0b,
    0x01170f08270a27270a270f080a0c272f270a090e]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6482 : Checked
    (route true [8, 12, 10, 7, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f2f271f0a0b09171f0f2f090b090a2f27082f270a1f1f0a0a090c]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos6729 : Checked
    (route true [8, 0, 9, 4, 5, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f172f270c090a270d]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
