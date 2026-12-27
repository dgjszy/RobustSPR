import SPR.N8.Atlas445.Pos134

/-!
# Kernel checks of 791 closed cells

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
theorem tilePos0034 : Checked
    (route true [8, 0, 9, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos0401 : Checked
    (route true [0, 4, 2, 1, 3, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f170b170e170f0b170b1f1f0b0e17080b0f270b1f0e2f170f08170b0c2709272f0a0e0b1f080d]) (n := 100)
  decide +kernel

/-- 56 leaves below the indicated path. -/
theorem tilePos0564 : Checked
    (route true [1, 11, 13, 5, 9, 8, 3, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0b270f08171f080b0c0e17170f080f0b0c1f0f080f08170f080b0f17091f0f0f08080b0c0e0d080a,
    0x0f0808172f0f1f0908090e0c0d081f1f2f270f090c080e0f0b17170f080f0b0c170f080f08170f08,
    0x01371717170f08080e17170f0808171f0f0f0908090e0c1717170f08080e1717]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos0689 : Checked
    (route true [12, 2, 0, 8, 10, 4, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x171f08270f1f080b08171f080a1f1f0b091f2f082f0a171f08090c3f27081f170809271f090c0e0b,
    0x01171f082709370a271f090c271f080e]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos1001 : Checked
    (route true [10, 7, 8, 9, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x081f173f090c090b171f090a172709170a1f1f081f1f08170a2f0e2f1f09090c1717090a0b080d0c,
    0x011f27090f0f0f090b170a0f0f08170f17080f090b0c2717090a08271727]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos1009 : Checked
    (route true [1, 4, 13, 5, 9, 3, 8, 7, 0, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0127170827091f1717080f091f080e1f1f27080f0a0e17093f0f09080d0b1f0f080a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1210 : Checked
    (route true [12, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos1528 : Checked
    (route true [12, 0, 9, 10, 13, 4, 12, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09080b1717170808271f0f0e080b0a1f270817170f08082f090b271f17080b0a0e0c0f0f08170e09,
    0x0f0a0b080f1f0809171f0f080837092f1f080a0e0f0f0f080f0e0817091f1f170b0f0f080f0e0c17,
    0x010f27080f0f0a17]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos1647 : Checked
    (route true [5, 6, 3, 9, 8, 11, 0, 5, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01272f091f0a1f1f08170a091f17080b272f2f080927172717080e090b2f1f08271717080b090a0c]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1704 : Checked
    (route true [3, 11, 7, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f172f2709082f091f1f270908372709090c082f172708270937272f09080c080d1727170908090e,
    0x010f1f08]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1940 : Checked
    (route true [3, 2, 13, 4, 5, 0, 8, 2, 10, 11, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01372f37270e081f0b372f0e2f27092f0e0c0d081f172f081f0b0809]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos2017 : Checked
    (route true [6, 11, 5, 0, 1, 3, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011717091f1f0b0f0f090b270e0a1708]) (n := 100)
  decide +kernel

/-- 59 leaves below the indicated path. -/
theorem tilePos2169 : Checked
    (route true [6, 3, 9, 8, 11, 5, 0, 2, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x170f080f0e0f0f0e090d171709080f3f0e0f0f0f0e0e090b17170e0f080f0f0e17090f080b0a0c0d,
    0x0b0f0f0e0f082727090f090f080b0a0c1f1f0f080f090f0a0e2708170f080b0f0f080f0e0f0f0e09,
    0x011717081709270a17080f0f080b2f0f08370e1f0f0e0f0f0e090d1f0f08081f0f27090f080e]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos2733 : Checked
    (route true [13, 2, 11, 7, 12, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117172f0808270a1727270b081f0a0b]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos2782 : Checked
    (route true [3, 2, 1, 11, 0, 5, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17090817170809272717090827090a0c3f270a2717090c2709081f27082f091f270837090c2f080d,
    0x01271f1f0817092f0d080f1708092f2f27081709082f090a2727]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos2937 : Checked
    (route true [5, 3, 7, 9, 11, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x082f17080a0c2f1f17080a2f1f081f082f270a27080a0c0e271f0a2f1f0a1f2f081f2f080a0e0c09,
    0x011f1f0a2717]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos3081 : Checked
    (route true [5, 3, 7, 2, 4, 6, 12, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a171f080f1f0809171f080f0f08090a0c171f080f17080917170827090a172709171f090a0c0e09,
    0x012f1717080b171f170a090a271f17080a0c1f1f17080a270c0e1f1f0f0908170f0f080b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3481 : Checked
    (route true [12, 9, 12, 3, 4, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3852 : Checked
    (route true [12, 3, 7, 2, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos3914 : Checked
    (route true [0, 1, 10, 1, 9, 4, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01273f081f0a2f0d1f0a]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3958 : Checked
    (route true [11, 3, 9, 1, 7, 1, 6, 5, 11, 10, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x370d092f0827080f173f0d170a2f08092f080b0c0d170a170a2f0d1f0f2f0908270d170a170a0809,
    0x0117170f172f0d092f0827080f173f0d170a2f08092f080b0f17]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos4219 : Checked
    (route true [6, 4, 12, 10, 8, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f0a171f0937270a0b170e09171f0908171f09171f092f0a090f1709082f0e0a]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4375 : Checked
    (route true [12, 7, 1, 10, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f090f0f0a0f090a0f0f080f0b17090f0f080f0f080a0f0f08090a1717092717090a0e0c]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4428 : Checked
    (route true [13, 4, 5, 8, 10, 0, 9, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f09271f090b091f1f0a37171f090a0b1f2f083f0a27171f080a27170f090a27370a0c0d0b09080a,
    0x011f1f0b1f1727080a270b090f17091727090b1f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4837 : Checked
    (route true [7, 12, 3, 9, 8, 6, 11, 5, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090b0a1f2f0a2f270a0a0908171f091727090f1f090a09271f0a27171f090b1f272f080b0a09080c,
    0x01171f27080b1727090a272f0a271f090a091f2727080b1f1f1f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4909 : Checked
    (route true [1, 2, 6, 4, 5, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0a0e0c1717081f0a2f1f081f091f1f080a1717081f09370a1f0e0e0c0b271f092f0a082f270a0d,
    0x0127170a2f270a370a1f1f08]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5038 : Checked
    (route true [2, 1, 7, 10, 4, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117172f0d27080d]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos5149 : Checked
    (route true [2, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x012f17172f0d1717270d091f081717270d091f080c0b27080d09]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5711 : Checked
    (route true [2, 4, 5, 3, 0, 8, 2, 11, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f08170a0f17081f0a0c080d0b0f0f081f0a1f2f080f0f08170a080b091f1727080b371f0a090e,
    0x01170f0927170a081f1709170f090f0f080a080f0f08170a]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos5756 : Checked
    (route true [10, 11, 9, 5, 8, 0, 10, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f090a170f0f080a1717081f0a0a0d091f1f17080a271f08370a0a2f1f1f080a1f170817090a0908,
    0x011f171f090a270e270f0a1f1f090c170f09170f080a1f0f082f1708090c0d1f17080e0a0f0f0a17]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5953 : Checked
    (route true [6, 11, 5, 0, 1, 9, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x0127372f0b0a]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6219 : Checked
    (route true [10, 0, 4, 9, 12, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x27091727090a2f0d2f171f09092f270f08090e1727090d2f0c2f1f0a271f0a0e171f090d370c0a09,
    0x0117]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6529 : Checked
    (route true [9, 5, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01170f0f2f0917171f2f080a37081f0c0b0e170d17370a0e090a270c]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos6713 : Checked
    (route true [8, 13, 4, 9, 12, 10, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f1f272f080b0a]) (n := 100)
  decide +kernel

/-- 49 leaves below the indicated path. -/
theorem tilePos6856 : Checked
    (route true [5, 3, 0, 2, 4, 13, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0a171f081717080e090b270f081f0f08170f080e0b080a171f1f082f0809171717082708090a0c0e,
    0x170f08170f080a0c1f0f080f0f081f0a09371f17080e0b27170a2f170f080e0b081f171709091f17,
    0x01170f0f0a0f17080b092f3717170a0b090a]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos6936 : Checked
    (route true [7, 11, 5, 2, 1, 10, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x011f2f1f0a0b1f37090a1f27081727082f0a172708270a171f082f0a0c0d0b171f27090b0a09]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
