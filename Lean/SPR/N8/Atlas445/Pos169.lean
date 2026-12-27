import SPR.N8.Atlas445.Pos163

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
theorem tilePos0188 : Checked
    (route true [12, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos0447 : Checked
    (route true [4, 9, 10, 1, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0b0f080917170f0808170b0f17080f08090d170b271f082f082f0a271f2708080b2f2f080d1f0908,
    0x013f170f08090f171f08081f0d1f080a1f0b17170f0a080f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos0527 : Checked
    (route true [5, 9, 1, 6, 5, 4, 3, 2, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0837090b1f371f1717080a081f09271f082f09270c0e0b0c17371f170b0b0f170f090b0c2f080b08,
    0x01172708170e2f171717080b270e0f17170a170e0b0a]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos0916 : Checked
    (route true [5, 8, 9, 3, 0, 11, 9, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x17092f0b09371f091f17090b170f092f0b0a082f1f08370b1f2f09082f17082f0b2f2f0908090e0c,
    0x01270f09370b0f17081f0b0a17170b270f080a170f08170f080a090e1f1f092f0b1f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1048 : Checked
    (route true [5, 4, 2, 8, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x2709080b371f2f091f1f0a09270f0f092f0a0b1f3f0b081f1f090c0d1f080b091727270f08090b0a,
    0x013f1f3709271f081f1f082f0a0b0d3f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1183 : Checked
    (route true [12, 0, 1, 11, 2, 1, 5, 0, 4, 2, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1,
      0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos1460 : Checked
    (route true [6, 9, 12, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f1f082f1f0f08080b1f0e09270c]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1589 : Checked
    (route true [7, 3, 1, 13, 9, 4, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f0e2f1f1f092f0e080c2f3f2f09082f272f09081f27080e0c0d]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos1605 : Checked
    (route true [7, 10, 1, 13, 9, 11, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01172f082f17091737081f0b2f3f090e0a0c271f2f080a3f271f2708080a371f27080a0e0c0d]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos2101 : Checked
    (route true [3, 1, 13, 11, 9, 5, 8, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e170b08172f2f270f0f080b0a08090e170f2708170f08170f080f0e0a0809271f0b2f080e0c0d08,
    0x01271f092f091f2f170b170b17270f08080e091f1f1f1f0b082f17080e090c271f17]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos2124 : Checked
    (route true [2, 13, 4, 5, 7, 2, 1, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080f0f080e0d17092f1f0b1f0a1f1f082f0a0e0f0f08270b270a0f0f080f0e17090e0d0c0837090b,
    0x01272f0b0f0f080f0e271f08170e0c0f0f08170e27170f080b270e0c0d083f092f0f091f1f0e0f0f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2626 : Checked
    (route true [0, 2, 13, 11, 12, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f090f0e]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos3252 : Checked
    (route true [4, 3, 9, 8, 5, 7, 6, 11, 7, 5, 10, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f09171f0808172f080c0b1727090a3f2f2f090b2f270927080a092727092727090a2f2f0a0908,
    0x011f1f08]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos3287 : Checked
    (route true [2, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x0d09091f270908271f17370d09093f080c1f271f2f0909091f2709082f1f37091f0b1f08090c0b0d,
    0x011727271737]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos3522 : Checked
    (route true [2, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117172f0d1717092f0d0b172f0d1717092f0d0b0c27080d]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos3647 : Checked
    (route true [2, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f17370d092f08091f2709080b2f1f172f0d0927082f0809272717370d092f08091f2709080b0c0d,
    0x01172f1f172f0d09270827080927]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3674 : Checked
    (route true [12, 9, 1, 7, 5, 9, 12, 3, 11, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1,
      6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos3973 : Checked
    (route true [4, 9, 1, 7, 10, 5, 9, 1, 0, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090c080f0f1f27080f0a0d090f0f2727080f0a0d090c0f3f0f0a090f0f1f0f0a0d090c080b0f0a09,
    0x010f0f0f170f0a0f0a0d090f0f170f0a0f0a0d090c0f0f0f0f0a0f0a0d090f0f0f0f0a0f0a0d]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos4614 : Checked
    (route true [6, 9, 4, 12, 10, 13, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a081f270a3f080d0b27270a17170a081f1f0a0d1f1f081f1f080a2f270a08171f0a2f080d0b09,
    0x01272f0a171f0a081f1f0a0d1f2f080c2727092f27090a1f17082717]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4949 : Checked
    (route true [8, 6, 9, 4, 12, 10, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0a0a171708270b0f0e271717080f0f080a091f0e0a2f17082f1f17081f1f0a0b090a270e0d0c0b,
    0x01171f0a2f270a0a1f1f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos5016 : Checked
    (route true [2, 1, 7, 10, 11, 1, 9, 1, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717092f0d1717092f0d0c27080d]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos5266 : Checked
    (route true [7, 10, 11, 1, 9, 7, 3, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x0f173f0d170a2f08092f080f17172f0d172f0d0c0d2f08170a092f080b0c0d170a3f0d173f0d0a09,
    0x0117170f173f0d170a092f082f080f17172f0d172f0d0c0d2f08170a092f080b]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5269 : Checked
    (route true [2, 1, 7, 10, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x0117370d1f08]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos5320 : Checked
    (route true [3, 9, 1, 7, 3, 11, 9, 1, 7, 3, 4, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0937080d170a3f27080d170f173f3f0c3f27083f27080c0b2f080d170a0937080d170a3f27080d0c,
    0x01170f173f3f0c172f0d172f0d0c0b2f080d170a]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos5581 : Checked
    (route true [2, 0, 5, 3, 1, 2, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012727092f270f080e270a170f080f0a270f081f0c0f0a0e0d0b17170e091f17090f090c1708]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5649 : Checked
    (route true [7, 5, 3, 1, 9, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x081709172f0a0f0f08270f0f080f0f080a0c0e2f091717170f0f080f0b0a0c0e0b080f1708090a0c,
    0x011f0f0f080f0b0f090a0f0f0f080f09]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos5774 : Checked
    (route true [3, 1, 6, 2, 4, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a0c0f170a0f0f080f17080a080f0f08091727083f0a1f090a2f1f0a1709171f0817090a0c0d08,
    0x17080f090f17080f090a1f270a1f091f170a17090a0d172f0a170927170a0f090a0f0f080f093f0f,
    0x010f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos5945 : Checked
    (route true [4, 12, 7, 10, 1, 2, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x08372f0b083f1f0b091f2f170b080b0a171708171708091f0e2727090b2f3709271f1f09080b0a0e,
    0x01371f091f0b171f082f0b27170b370e0d172708270b09081f1f090b1f2f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos6125 : Checked
    (route true [11, 10, 13, 12, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x170b0f0f080f0a170b0f1f080f0a170b0f0f08170a0f0f080b0f1709170a1717080b0d080c0a090e,
    0x011717082f0f0f0f0a09170b0a1f17091f0f0f080f0f08080c08]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6258 : Checked
    (route true [10, 9, 7, 4, 6, 12, 3, 9, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f0f08270f081f0a0c170e1f17080f0f08170a171717080b170f090a0d1f0f080e0c09]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6266 : Checked
    (route true [12, 10, 9, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x09170a0b1f1708171f0f08170a0c0b08271f090a091f1f1f0f0a090b27170a0a172709170a080e0c,
    0x010f0f080f0a170e272f08270a1f0f0f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos6560 : Checked
    (route true [8, 0, 2, 11, 5, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01270f17081f172f090a270e0b270c1f0d09]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos6790 : Checked
    (route true [2, 10, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x011f2f09]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos6862 : Checked
    (route true [11, 6, 5, 3, 0, 2, 11, 13, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x010f0f081f0a0f0f0a091f0b0f0f0a170b081f0f082f0a1f0f09270b0b0f0f08270f080b080a]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos6876 : Checked
    (route true [3, 7, 1, 9, 11, 13, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x01171f081f0f2f08090c]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos6881 : Checked
    (route true [9, 4, 6, 12, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x010f2f0a170f081727090a0f2f09080f3709270e17170b080b09]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
