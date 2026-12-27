import SPR.N8.Atlas445.Pos027

/-!
# Kernel checks of 765 closed cells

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

/-- 83 leaves below the indicated path. -/
theorem tilePos0140 : Checked
    (route true [2, 5, 0, 4, 9, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0176 : Checked
    (route true [8, 0, 11, 2, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5,
      4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1209 : Checked
    (route true [8, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1445 : Checked
    (route true [3, 1, 11, 9, 13, 5, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0c270e0d2f2f271f08082f2f1f08080b271f080c09271708170c0e172f1f1f080b09170c170e0d08,
    0x012f272f09081f2f080e1f3f092f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos1467 : Checked
    (route true [8, 11, 13, 9, 12, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f1f27081f0e0a09272f0b270e0d]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1566 : Checked
    (route true [6, 4, 5, 8, 0, 2, 10, 13, 4, 12, 7, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x01372f0937272709080b37270917171708080f2708090b0a]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos1660 : Checked
    (route true [12, 8, 10, 9, 11, 7, 5, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080837092f272f1f090e082f090b2f1727080b2f090a1f1f091f2f082f090b171f0827090a0c0e08,
    0x013f2f270b1f093f1f090c0e372f0b270a27091f1f2f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2186 : Checked
    (route true [12, 8, 9, 10, 11, 5, 7, 2, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x270f090e1f2f270b17090e0f0f0f080b1709170f17080b0a0f0f1f080b3f090f2f0b17090a0c0e08,
    0x0117]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos2865 : Checked
    (route true [5, 10, 1, 11, 12, 6, 3, 8, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x091f3709082f0c0a2f272f080a270c0e2f1f082f081f272708370e090a2f1f080c272717080a0e08,
    0x01170f1f0809170c1717]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos3104 : Checked
    (route true [12, 1, 11, 6, 2, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f081f092727082f09081f17080e0c2f1f17080c170e0a3f2709170e2f27090f081f0e0c370a080b,
    0x0127270c17080f1708170a37091f17080e1f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3325 : Checked
    (route true [12, 9, 12, 10, 4, 9, 1, 7, 6, 11, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1,
      6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3327 : Checked
    (route true [5, 10, 11, 9, 1, 7, 6, 11, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f3f2f081717090a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos3993 : Checked
    (route true [2, 7, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x012f1717370d17270d172f0d1f080b0c0d2f0809]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4367 : Checked
    (route true [5, 11, 0, 8, 3, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a172f0908270e0d27272f080a3f272f08370e0a0809372f2f0c08171f2f0808090b17271f08090e,
    0x012f2f092f172f090a170e081f2f2708]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4465 : Checked
    (route true [10, 11, 0, 9, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f09270f090a371f0a0e17270a17270a090f1f090e0c37170f090a170f170a090c082717080d090a,
    0x01173709270f27090a1f0d1f080f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos4636 : Checked
    (route true [10, 12, 13, 9, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e0a271f082f27081f3f0a2f371f080a0b370d1f170f080a17270a1f1709080b2717080d090e0a0c,
    0x012727172f0a2f082717092f08091f1f090d]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos4637 : Checked
    (route true [4, 5, 0, 3, 1, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f17082f092f1f08091f1f081f090a]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4677 : Checked
    (route true [11, 5, 0, 1, 3, 6, 9, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0a270908272f0a2f27090e2f3f0a1f2f090e080d37171f081f270827090d080b27270a370b090a,
    0x013f2f2f0808172f08092f17091f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4811 : Checked
    (route true [9, 4, 0, 12, 8, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0827270808271f080e1717081f092f1f09171f090e0809171f0827270808270f17081f0908090b,
    0x011f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos4965 : Checked
    (route true [10, 2, 8, 6, 7, 5, 4, 3, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f2708270817081f2f0b27082f1f08092f08372f092f0827080a271f09080c]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos4996 : Checked
    (route true [0, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f2f27080909]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5014 : Checked
    (route true [8, 7, 3, 11, 1, 9, 1, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos5064 : Checked
    (route true [2, 1, 7, 3, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01172f1717270d091f081717270d0927080c3f270b0b2708090d]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5268 : Checked
    (route true [0, 10, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0d0f0f09270d0b080f0a090c0f2f0f270d0f0a08090f2f0f0f09270d08170a090c0b1f0a09270a,
    0x010f0f270f0f09270d0f0f09270d0b080f0a090f2f0f0f09]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos5439 : Checked
    (route true [11, 2, 12, 0, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f08170f0f080f090b0f0f080a0c]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos5741 : Checked
    (route true [0, 9, 11, 5, 7, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1709170f0909080a1f170f0809272f091f1709090a0e0c0d0f0f080f0f0a0f090a09171f0817090b,
    0x0a0f0f090f0f081f090a0e0c17170f0a0a2f0b1f17082717092f090a0e2f0f0f08090f2f0837091f,
    0x0117170f090a2f0b0f0f090f0f082709]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5760 : Checked
    (route true [2, 5, 1, 7, 10, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0f0f091f0f080a0f170a090b0e270f0f09272f080a0b1717090f0f090f0f090a0b1f1f0a090e0c,
    0x01271f082f0a170f0917]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos5826 : Checked
    (route true [0, 5, 8, 3, 6, 11, 9, 5, 10, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17080f1f08090b2f1f0a171709170f0a081f170a1f170a080d0b170f0a0f17080f0f080a08090a0c,
    0x0127171f080a171f080b17170a0f0f080f0f080a08170f0a090a1f1f081f0f0f080a0917]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos6105 : Checked
    (route true [2, 7, 10, 4, 13, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x1727090b0c0f0f091f1f091727080908171f081f090a172f080b0f1709172f080a1f27090b0c0d09,
    0x011717170a09370b2f1727082f0a093f0b0d0f0f0837092717090a172f0a0b0f17083f0a]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos6124 : Checked
    (route true [8, 4, 10, 13, 12, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x010f0f170a1f0b0a]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos6326 : Checked
    (route true [0, 9, 4, 1, 12, 3, 7, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0e271f1f0a09270c0d092f2f2f09093f2f3709270b090e373f1f0b2f0c2717082f0b2f0c0e090d0b,
    0x011f2f081727091727090a0f1f090c2f1f1f0a091f17080c]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6419 : Checked
    (route true [3, 5, 7, 9, 4, 6, 5, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2717080a270c2f0e2f17092f0a2f0b1f17082f0b1717081f0b0a0c372f08371f0b0a1f270a0c0e09,
    0x012f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6576 : Checked
    (route true [11, 12, 3, 1, 0, 2, 11, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f0b0f0f091f0b170f09270b0f1f081f0b09080a271f090f0f09081f0b170f083f092727080b0a0e,
    0x011f17092f1f0a1f1f090908]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6667 : Checked
    (route true [11, 6, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01172f1f0827081f0b270f0a270b170f080f0a1f1f1708080b090a0c]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos6693 : Checked
    (route true [11, 13, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01171f1f08170b0f170a0f0f080f0a1f0b170f091f0b080e0a0c]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos6696 : Checked
    (route true [0, 1, 13, 4, 2, 5, 10, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x08370d0e0c170d1f170a270f0f09370a370d0e1727091717090a1f27090d0f0f0a080e0c1f0d0a0b,
    0x01270f27090a170d2727170a091f0d0a171f0a1f2f0f080a371727090a17170a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
