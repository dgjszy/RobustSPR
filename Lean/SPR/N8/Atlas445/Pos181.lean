import SPR.N8.Atlas445.Pos175

/-!
# Kernel checks of 757 closed cells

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
theorem tilePos0246 : Checked
    (route true [12, 0, 1, 2, 4, 5, 0, 1, 5, 0, 1, 1, 0, 5, 1, 2, 11, 3, 1, 0, 5, 4, 3, 2, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos0462 : Checked
    (route true [5, 0, 8, 10, 4, 5, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01271f08171f082f090b370c1f1f27080b0a270e]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos0647 : Checked
    (route true [12, 11, 8, 10, 5, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0b081f0f0817090f080e1717080f0b0f0f080f0a1f0b09271f092f0b3f080e0b3f17270b17080b0a,
    0x01370f0f080b1f0f090a0f17]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0751 : Checked
    (route true [8, 0, 5, 1, 3, 1, 5, 0, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos0793 : Checked
    (route true [1, 9, 7, 6, 11, 13, 12, 9, 3, 8, 4, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01172f2f0b0c1f170b0b]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos0800 : Checked
    (route true [2, 8, 11, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012f1709]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos0831 : Checked
    (route true [4, 3, 7, 2, 7, 1, 5, 7, 11, 9, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x091f0d0d0f0b090b270f17370d270c170c0d092f17091f0f0f09170d09170c0d0f0b0b0a0f08090d,
    0x09090b0a0f271f090a170909271f27090b2f3f0f0b0b0a2f0827171717270d0d2f0c0d092f170f17,
    0x010f0f09371f0f17]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1434 : Checked
    (route true [7, 2, 10, 13, 11, 7, 12, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127170b1f092f2f1f0908172f080e271f090c0d27170909]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1529 : Checked
    (route true [7, 9, 10, 13, 4, 12, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x013f170b1f091f0f09170b1f0f091f0b2f1f090e0c0d2709]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos1712 : Checked
    (route true [9, 11, 6, 0, 12, 8, 10, 11, 7, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x012727270908172f08091f1f1f09080b]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos1888 : Checked
    (route true [4, 5, 10, 7, 1, 6, 10, 5, 7, 11, 5, 9, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0b2708170a090c1f0d2f080f270827080a0f0b0927270808091f170f270809272708080f0b0e0a,
    0x011f271717172f090d0f0b2708170a091717172f090d]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos1973 : Checked
    (route true [8, 9, 6, 10, 5, 4, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f0c3f3f080f1f0a2f2f091f0b081f27081f27081f0b080d09171f1f08090c27272f0809270c0d08,
    0x012f37370d09]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos2030 : Checked
    (route true [4, 12, 7, 1, 3, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f17081f0917091727081717082f09270e17170817090b083f1709090a1f170917170827090a0e]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2050 : Checked
    (route true [6, 11, 5, 7, 2, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x08082f09371f080a171709170f0817091f17082f0c1f0e0d08170f08091f27082717080827090a0b,
    0x013f1f17]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2110 : Checked
    (route true [10, 13, 11, 2, 12, 8, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x081f0a09170f090f17080a170f090f17080e2717090a0d091f271f08091f2f2708091727090a0d08,
    0x01270f17]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos2152 : Checked
    (route true [3, 1, 13, 9, 4, 5, 8, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0117171f081f172f09171f1708080e090c08]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos2219 : Checked
    (route true [13, 5, 0, 11, 2, 6, 5, 10, 8, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f1709171f0f0a090c1727080b0f0f08170b0a]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos2932 : Checked
    (route true [5, 10, 7, 9, 4, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x092f2f080a2727083f27090b1f1f0837090a0c271f083f091f1f0827090a2727081f1f080a0c0e09,
    0x0127270a1f081f2f091f080a2f2f0a0c27270a2f0c0e1f170827]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3186 : Checked
    (route true [12, 3, 9, 7, 8, 6, 4, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271709]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos3385 : Checked
    (route true [4, 5, 9, 1, 7, 11, 3, 5, 9, 12, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5,
      5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3727083727080b2f080c0d170a093f2f0a080f173f3f0b2f083f3f0b2f080c0d170a09372f0a080b,
    0x010f173f3f0b2f08]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos3941 : Checked
    (route true [10, 9, 0, 1, 9, 5, 1, 6, 4, 10, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f1f090f0f0f092f0d090f0f2f09092f0c0c08370f0f0f09270d090f0f3f09090c080b170a090c,
    0x010f3f0f0f0f09270d090f0f0f09270d090c082f0f0f0f09270d090f0f0f09270d090c080b170a09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3951 : Checked
    (route true [2, 0, 1, 6, 5, 11, 10, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3996 : Checked
    (route true [3, 4, 9, 1, 7, 3, 4, 1, 9, 7, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0d092f082f080f172f0d170a2f08092f080b0c0d170a09370f0a080d170a0f3709270d2f080d,
    0x01170f170f172f0d092f082f080f172f0d170a2f08092f080b0f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos4042 : Checked
    (route true [2, 1, 7, 10, 11, 1, 9, 7, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f0d]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4355 : Checked
    (route true [9, 11, 5, 0, 10, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f09082f0e0d0b1717082f0a170f0a171f081f0a081717081f0a1f1f08270a080d0b091727090e,
    0x011f17082f0a1f1f08270a271f082f0a083f270a]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4576 : Checked
    (route true [12, 10, 8, 9, 11, 0, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f080a1f17083709271f0837090a0c0e1f270a271708271f080a0c3f370a1f27091f27090a0c0e08,
    0x01272f0a2f2f082f370b0a0c1f1f081f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4616 : Checked
    (route true [11, 12, 10, 13, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f0a17170a081f270a0d0b27270a170f082f0a0b090e1f1f08170f081717080b270a271f08090e0a,
    0x011f2f0a1f1f0a0f0f0a082717080d37]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4675 : Checked
    (route true [12, 10, 13, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f0a0b271709170f090f17080a0b090e173f090c171709172708270a0f27081f0a091737090c0e0a,
    0x011727081f0a1f2709171709]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos5752 : Checked
    (route true [4, 9, 5, 8, 0, 10, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0f08090a271f081f27090a082f1f091f0f0827090a0f17090f0f090a272709271f090a0d08090b,
    0x01171f09171f090a1f170f080a1f1f090a091f1f0a172709370a09081f27091f0f08]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos6045 : Checked
    (route true [2, 11, 12, 10, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x01373f0b1f270908]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6047 : Checked
    (route true [8, 9, 11, 12, 10, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x011f170b2f0a272f0b2f0a1f170b2f08270f080a0d0c2f2f081f0b0b]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6179 : Checked
    (route true [2, 3, 8, 11, 6, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a0e271f0a2f270a271f080a092f1f0a081f1f0a0e0c2f2f2717080b091f2f1f0a0927080c270e0d,
    0x01171f0b2717080a2f170a08271f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6353 : Checked
    (route true [5, 3, 1, 2, 4, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x17081f3f0b2f0809371f2f1f080b091f3f09080a27370a0c272f0a0e272717080a2f08170c170e08,
    0x011f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos6354 : Checked
    (route true [0, 12, 3, 1, 2, 4, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f1f17082727082f080b09272f1f27092f080b090a1f1f0a0c1f270a0e]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6841 : Checked
    (route true [11, 5, 3, 0, 2, 11, 6, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x170f0a1f17080b08170f27090b0f0f08170f0a0b091f170f0a0b080a172f091f081727170a090a0e,
    0x01170f081f0f0a09271f080b]) (n := 100)
  decide +kernel

/-- 53 leaves below the indicated path. -/
theorem tilePos6859 : Checked
    (route true [7, 2, 4, 13, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f2f08090f17090b080f17090f170909171f090f0f090f0f09090b080a172f09172f090a0c0d0b09,
    0x09091f0f1708090a0d0f0f091f0b0f0f090f0f090f0f0909080a0f1f080f0f090a0c0f0f09170b1f,
    0x01271f0a2f1727081f1f0a0a090b0f17090f0f090a0f1f081717]) (n := 100)
  decide +kernel

/-- 55 leaves below the indicated path. -/
theorem tilePos6865 : Checked
    (route true [5, 10, 0, 2, 11, 13, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f170909170f0a170f08370a090b270f0f08170a0b08170f0a1f0f080f0f080f0f080a0b090a0c0e,
    0x0f0f081f0a090a0c0f0f08170a0f0f09170f080a0b170f0f090b080f0f09170f0a0b0f0f0a080a17,
    0x01170f0f080b0f0f0808170f0f08090a0f0f08170f08170f0f0a0b0e090f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
