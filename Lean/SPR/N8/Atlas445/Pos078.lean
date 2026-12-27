import SPR.N8.Atlas445.Pos072

/-!
# Kernel checks of 779 closed cells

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
theorem tilePos0239 : Checked
    (route true [8, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos0434 : Checked
    (route true [12, 7, 13, 3, 9, 4, 12, 8, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0809272717080e0b0c0a1f170b170a270b2f170b2f1f1708080e1f17090b1717081f170b0b0a0c09,
    0x012f1f27080e2f1f1f08082727080e0c2f0b1f0f08370b271f1f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos0526 : Checked
    (route true [2, 1, 6, 5, 4, 3, 2, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01271f2f081f0e17080b]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos0731 : Checked
    (route true [2, 10, 8, 6, 5, 4, 9, 10, 13, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f27170b08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0796 : Checked
    (route true [2, 10, 8, 4, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0137]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos0878 : Checked
    (route true [10, 9, 8, 7, 11, 9, 7, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01171709270a273f091717090a08173f092f27170a09080c1f17370b09270c0d]) (n := 100)
  decide +kernel

/-- 54 leaves below the indicated path. -/
theorem tilePos1161 : Checked
    (route true [9, 4, 5, 0, 1, 2, 5, 0, 1, 11, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9,
      1]) := by
  apply checked (s := stream [
    0x0f0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0c0d0908,
    0x0f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0f0f0f0f0f09090f0f0f09090a0f0f0f09090f,
    0x010f0f0f0f0f0f0f090f0f0f09090f0f0f09090a0c0d080f0f0f0f09]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos1271 : Checked
    (route true [6, 4, 12, 7, 9, 1, 10, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127272f0809171f08172708090b2f0e]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos1301 : Checked
    (route true [2, 1, 10, 11, 13, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f080f0a27272f08082f0b3f0a1f1f080d1f092f1f08270a2f091f08270d080c]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos1401 : Checked
    (route true [2, 1, 10, 11, 13, 0, 5, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x271f0817090a170f081f092f0e0c2f1f080e1f1f081717080a270c2f091f17080e0d2f1f0d1f0e08,
    0x011f1f082727080b1f09]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2020 : Checked
    (route true [4, 12, 0, 1, 3, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01172f170b091f0e170f090f0e1709171f090b1f080f0f090e0a]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2113 : Checked
    (route true [12, 0, 4, 1, 3, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f0e0f0f0809170f0817270e1708170f080f0f09170a0e0d0c17090a0f081f0b2f1f0b270b0f080e,
    0x0117]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos2231 : Checked
    (route true [0, 11, 2, 6, 12, 10, 8, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b0e0f0f08270b0f17090a0f0f1708092f0f17080f0f08170a0c090b170f0817172708090b0a0e0d,
    0x010f0f0b0f0f080a0f0f08170a0f0f081f082f17080a]) (n := 100)
  decide +kernel

/-- 64 leaves below the indicated path. -/
theorem tilePos2262 : Checked
    (route true [9, 1, 10, 11, 6, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f17270e090f0f08090d0a17080f0f0f0f08080c0f1f08090f080b170f09270f080b0f080e0c0d08,
    0x0f0f080f080b170f170a090e0c0f0f0b17080f0f081f0b0e170f0f080f0f08090c0f17080f0f0809,
    0x0f09081709171f170f0b1f090a080f1708090d0c170f0f0f0808090f0f080f0f080f0f08090c0f08,
    0x010f0f0817090f17]) (n := 100)
  decide +kernel

/-- 49 leaves below the indicated path. -/
theorem tilePos2285 : Checked
    (route true [12, 0, 8, 2, 10, 4, 5, 0, 8, 6, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0827090a27271f09080b0e0f0f080f0f08090f0f082f090a1f1f2709080b1f1f08171f08090e0c,
    0x08371709090f17080f170837090817170f0908090d0a372f0f17080e17170909080b0f17082f090f,
    0x01170f0f08170e080f0f081f09091f171708]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos2334 : Checked
    (route true [2, 5, 10, 7, 1, 10, 7, 4, 5, 9, 5, 1, 5, 10, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f270827080937081f0f2708270809272708080c]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos2430 : Checked
    (route true [3, 1, 9, 11, 6, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f092f0e270d37092f27082f09080a0c2f1f27090a37271f080a0c1f0e0e27372f090a082f2f090d,
    0x013f3727083f090a27270927]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos2593 : Checked
    (route true [8, 7, 13, 9, 4, 3, 12, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08170e17370b1f0e0a1f272f0a091717080e0c2f370b2f1717080b0a3f0e271f17080a1f0e0c0d0b,
    0x012717082f0a271f0a0c3f2f0a1f0e0d1717]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2616 : Checked
    (route true [11, 5, 3, 8, 7, 2, 13, 4, 12, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x012f3f272f0908092f1f27080917270809272f09080a1f2f27081f0e0927272f08092f080a0e]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos2904 : Checked
    (route true [9, 4, 0, 5, 10, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f171f08270a090c0e1f170a2f080d0b271f0817082f1f090d172f082f0a1f0f09082f270a0d0b09,
    0x011f0f08270a1f1708270a0e37270a0d170f08270a1f27091f0f080a0c271708370a]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos3068 : Checked
    (route true [12, 3, 7, 2, 4, 6, 5, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080e17170827091f2f082f090a1f171f080937172708090a0c1f3f092f171f08090a27370a0c0e09,
    0x012f2f1f270a0a270c09271f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos3277 : Checked
    (route true [2, 6, 1, 7, 5, 6, 11, 10, 7, 5, 5, 2, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x012f1f172f0d091f172f0d090c092f082f27172f0d1f0809092f27172f0d09090c2f080b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3281 : Checked
    (route true [12, 6, 11, 10, 7, 5, 5, 2, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos3516 : Checked
    (route true [12, 3, 11, 9, 1, 7, 10, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f173f0d2f08170a093f080f173f3f0c2f080d170a093f080b0c0d170a090f37090f0a080d170a,
    0x01170f170f173f0d2f08170a093f080f173f3f0c2f080d170a093f08]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos3545 : Checked
    (route true [4, 5, 9, 1, 7, 5, 9, 12, 3, 11, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5,
      5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f173f3f0b3f3f0b0c2f080d170a093f080f173f3f0c2f080d170a093f080b]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos4023 : Checked
    (route true [2, 1, 7, 3, 4, 1, 9, 7, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117172f0d0d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4047 : Checked
    (route true [8, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4371 : Checked
    (route true [4, 5, 0, 1, 10, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f081717080a1f170a2f270a0837370a272f0a080d0b1f27081f1f080a090a0f1f09171f090a0e,
    0x012f2f08272f08091f1f082f090b]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4521 : Checked
    (route true [0, 12, 10, 1, 6, 2, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f27093f270a17170908172f090e0b2f270a17170908091717090c1f17092f081f0c2f090a]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5070 : Checked
    (route true [2, 1, 7, 11, 3, 1, 9, 1, 7, 3, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f270b0d]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos5297 : Checked
    (route true [8, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f172f091f08270f370a271708090d271f09080c0a]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos5456 : Checked
    (route true [10, 0, 12, 4, 9, 7, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f170a0f0f0a1f27080f0f080a0f0f09170f090a2f0f081f0f080a0e0d0c0a0f17082f170a0a09]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos5655 : Checked
    (route true [12, 10, 1, 9, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a081f090a0c0f0f0f08090f17090a0f0f080f090f0f080b1f080f0f08170a0f0f08091f080a0c08,
    0x010f0f08170f0a0a0f0f080f0b0f090f0f080f0f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos5855 : Checked
    (route true [12, 10, 0, 6, 7, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a0f0f0809080c0b0f1f0a092f17081f0a0f0f090f0f090a1f0f091f1f080a080b17170a090a0c,
    0x010f0f080f092f0f0917090a270f08170f091f080a0f0f080f090f0f0a17090f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5927 : Checked
    (route true [11, 7, 12, 10, 1, 2, 4, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x082709271f08272f08090837271f09270b080b0a1f17081f27080b270e1f17081f27080b2f0e0a0e,
    0x012f2f081f2708092f270a272f0b09081f3f170b080b1f1f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5999 : Checked
    (route true [7, 2, 10, 11, 12, 7, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x011f2f08272f09091f0b]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos6708 : Checked
    (route true [3, 1, 6, 4, 9, 12, 10, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x08090a17270a0e0f27092f0f081f370a2f1f0808090a270f080e0d0c272717081f270a0c0a1f0e08,
    0x012f17170a170f081f1f08090d170e0a371f0b2f170817170a1f1708]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
