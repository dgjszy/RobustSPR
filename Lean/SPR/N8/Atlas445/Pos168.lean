import SPR.N8.Atlas445.Pos162

/-!
# Kernel checks of 740 closed cells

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
theorem tilePos0167 : Checked
    (route true [7, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos0299 : Checked
    (route true [8, 9, 4, 12, 7, 11, 3, 2, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x271f270808372f270f1f080b2f0e08090e0b2f171f081f0b09271f08170827272f08080b1f0e0e0d,
    0x01371f0817271f080b1f0a27080e]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos0337 : Checked
    (route true [4, 13, 12, 2, 8, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0809272f1f17080a0e0f0f081f0c0f27080f170908170c0e171f0c27170b1f1f0a08170c0e0a090b,
    0x01271f08270e171f081717080e270c1727090f0a170e]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos0908 : Checked
    (route true [9, 8, 3, 0, 4, 9, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0c0e1f2f091f170a093f2f0a1f2f08270a09080f17090c1f0f082f0a1f0f08370a091f0f080c0e0d,
    0x011f1f091f170909271f0a17170a09082f2f090c37270a1f1f0a09372f09]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos1010 : Checked
    (route true [8, 4, 13, 5, 9, 3, 8, 7, 0, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x2f1708080f1709170f0827090b17270b0a1f2f0f080b082717081f1f090927080c0d0e0b2f27090a,
    0x011f0f091f2f090e27082717090f0f0837092f17080a1727090c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1142 : Checked
    (route true [12, 1, 0, 11, 9, 1, 5, 0, 4, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1,
      0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1339 : Checked
    (route true [4, 13, 5, 8, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171f37091f0e17170b0f0e1f0d08170c09]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos1340 : Checked
    (route true [5, 0, 1, 11, 13, 5, 8, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012727272f080e09370b1f1f1f081f17081f1f080b0a090c171f2717080a170e091f0c0e]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos1472 : Checked
    (route true [5, 6, 7, 4, 1, 3, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0909271f0917170827091f0e1717082f0c1f0e0d170e0817370809171717081f09170e0827090b0a,
    0x011f272f09170e083717]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1584 : Checked
    (route true [12, 1, 7, 10, 13, 2, 4, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b2f090a373709271f090a0e2f2f091f17091f27082709080b1727082f17090b0a1f2708370a0e0c,
    0x011f37082f09272f1f091f09080b1f27]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos2108 : Checked
    (route true [0, 3, 13, 11, 2, 12, 8, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080f27080b0917170f08090e0c170f08170f0f080b0927170f080f080b0e2f2f0f080f0e090c0a0d,
    0x2708090c271f172f080b091717080f08270e0c0a170f0f082f0b091f0f0f080f0f080b090e1f0f0f,
    0x011f0f170b0f0f080e09171f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos2469 : Checked
    (route true [6, 11, 9, 0, 12, 3, 1, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f09]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos3062 : Checked
    (route true [12, 10, 1, 4, 6, 12, 3, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c172708170f080f0f081f0a090a171f1f37080a091717081727080f170817170a080b090a0c0e08,
    0x0f08170b0a1717090f2f080f1708090a0c0e170f0f080a1f0f0f0808170f080f0f08270f0808090a,
    0x01170f1708170b0a170f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos3067 : Checked
    (route true [5, 3, 7, 2, 4, 6, 5, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f0a1f0e1f1717080a2f271f080a0c271f1f080a3f0c0e09]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos3142 : Checked
    (route true [11, 0, 5, 3, 1, 11, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a271f0a170f082f0a0e0b1f270a0d27270827081f170a0d0f1708170a37170a08171f0a0d0b090a,
    0x01171f27172f0a090e270d0a170f0827]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos3169 : Checked
    (route true [10, 8, 11, 0, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f0a1f091f1f0a27081f0f08091f1f093709270e0e0c0d2f1f0a1f09081f0f08170a1f082f090a,
    0x01170f0a0f093f3f0a1f092717091f090e0c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3665 : Checked
    (route true [12, 9, 1, 7, 5, 9, 12, 10, 4, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1,
      6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos3838 : Checked
    (route true [11, 5, 7, 10, 8, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f171708092f1f083f27082f2f0827080b0a2f2f2f2f080a2f080e092f27092f09080a0d]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos4127 : Checked
    (route true [6, 4, 12, 7, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f1708091f2f090a]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos4361 : Checked
    (route true [12, 7, 10, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b371f0a1717080f0f080a0b09271708170f082f0a0b1f0f0827170a0b090a2727091f17090a0e0c,
    0x080f0f080a091f0f0827170a0b170f0a090a170f083f091717090a0e170f08270a3f1f0a27270908,
    0x010f0f08270a1727080f0f080a0b0f17]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos4468 : Checked
    (route true [12, 1, 3, 0, 11, 7, 9, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x370a0b1f1f1f080a09080a0c171f09271f17090a171f0a09272f0a17081f2f0a0f170908090c0a0e,
    0x011717080f3f0a2f1709090f1f1f080a27170909080a171709271717090a17370a0917170a17]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4695 : Checked
    (route true [5, 10, 13, 9, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x37090a170c090f1f091f1717080a37171708092f2f0a2727083f09272f090d080b090f1f090c0e0a,
    0x011f1717]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos5004 : Checked
    (route true [2, 1, 7, 10, 4, 1, 9, 1, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717092f0d1717092f0d0c27080d]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5115 : Checked
    (route true [3, 4, 9, 1, 7, 10, 11, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17370d170a2f08092f080f17370d2f08170a0937080b0c0d170a093f080d170a0f3f092f0d2f080d,
    0x01170f170f17370d170a2f08092f080f17370d2f08170a0937080b0f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos5411 : Checked
    (route true [2, 5, 4, 10, 8, 7, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f270927272f0b090b1f271f0a09271f0a172f1f082f0a0d090b08]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos5412 : Checked
    (route true [9, 5, 4, 10, 8, 7, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0a172f090c0d0d0b09172f093f37270a0d0b2f2f2f0a0d1727270a1f27092f1f080a0c0d0b0908,
    0x011f1f1f0a0b37270a1717171f08]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos5416 : Checked
    (route true [1, 10, 0, 9, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f2f1f080a371f1717080a1709271f0927081f170809172f17080a2f1f08090e0d0a0c]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos5830 : Checked
    (route true [8, 10, 6, 11, 9, 5, 10, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f080a1f2f090f17091727080a080c17170817090f17080a17270917170a27170a090b0c080d0a,
    0x080a0c08171717090a1f170f0817090a3f1f170f08090a0c080d171f083f0a1f1f08370a08170f09,
    0x01171717080a17170a2f271f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos5982 : Checked
    (route true [11, 0, 5, 1, 9, 6, 10, 11, 13, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x011f1f1f1f2f3f080e080d0927272f2f080c0d1f170b372f0a2f0b0c090a1f0b]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos5995 : Checked
    (route true [9, 4, 12, 7, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x011f27091f2f082f0d1f0c2f2f092f1f2f08090d170b0908]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos6223 : Checked
    (route true [11, 5, 9, 1, 3, 0, 11, 9, 12, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x270b1f1f09270b092f2f0b1f1f0b0a271f0b17170b0a09081f1f091f0f080a1f1f081717080a0b0e,
    0x011f1f09]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos6348 : Checked
    (route true [5, 3, 7, 1, 9, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f27272f1f08170c0e2f0d0a09]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos6530 : Checked
    (route true [4, 6, 2, 12, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0117170a371f0a272f1708092f270a0a1f170a080b09]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos6564 : Checked
    (route true [8, 9, 11, 5, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x010f1f08]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos6801 : Checked
    (route true [10, 8, 0, 4, 5, 9, 1, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x012f270a1f1f0a0a]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6817 : Checked
    (route true [4, 5, 9, 8, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x01171f0a1f271f0a0b271f1f0a0b0a091f27270a0b2727270a0b0a08]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
