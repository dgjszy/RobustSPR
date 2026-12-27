import SPR.N8.Atlas445.Pos100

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

/-- 62 leaves below the indicated path. -/
theorem tilePos0052 : Checked
    (route true [2, 5, 1, 0, 11, 9, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0076 : Checked
    (route true [8, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 82 leaves below the indicated path. -/
theorem tilePos0099 : Checked
    (route true [9, 11, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3,
      2, 1]) := by
  apply checked (s := stream [
    0x0f0f0f09090a0c080d090f0f0f0f0f090f0f0f09090f0f0f09090a0c080d090a0c0d080a0c0d0908,
    0x0f090f0f0f09090a0c080d090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f0f0f090f0f0f0909,
    0x0f0f0f09090f0f0f09090a0c0d080a0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f0f0f090f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080f0f0f0f0f09090f0f0f09090a,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos0355 : Checked
    (route true [8, 3, 11, 13, 9, 7, 5, 1, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x080b2f0c0e1f170b2727370c0b0c1f1f27080b270c0e0d17270b2f170e0c171f082f0e2f090d0a08,
    0x01372f3f0b0e1f2f080a1f1f0b2f2f3f0c0b0c1f2737]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0742 : Checked
    (route true [8, 2, 5, 1, 4, 0, 1, 0, 5, 1, 3, 1, 5, 0, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos0949 : Checked
    (route true [3, 8, 9, 6, 11, 5, 3, 9, 13, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01272708270b271f080f0a2f0d270b272f2f0b0e2f0d2709270a080c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1145 : Checked
    (route true [8, 5, 0, 4, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos1872 : Checked
    (route true [0, 4, 5, 9, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f2709371f0908370b271f17092708170b0d09]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos1908 : Checked
    (route true [2, 13, 4, 12, 0, 8, 2, 10, 11, 5, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e0d2f1f0b2f1f092f0e0837272f08080d09271f2f082f2f090c08272f2f0c080d272f370c08090b,
    0x0137270b270e272f092f0c1f0e083f271f08081f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos1923 : Checked
    (route true [6, 5, 0, 8, 2, 10, 4, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f270809170e1f0c]) (n := 100)
  decide +kernel

/-- 52 leaves below the indicated path. -/
theorem tilePos2048 : Checked
    (route true [11, 12, 0, 2, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x081f0e0c0d1f0f080f0e090b3f0f0e1f170f0e0b0f08170e0f0f08090b0a1f0f0808170f090f090e,
    0x0a0f080f0f090e271709270a0f08170e0c170f09170f080b270f0e0a1708170f090e170f09270e0f,
    0x01270f092f0c0f08170e170f08090f0f080f0f080b170f0e]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos2156 : Checked
    (route true [6, 2, 11, 5, 8, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f08270a1f0b0f2f08270a1f1f0f080c081f17091f270f080c080b09]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos2253 : Checked
    (route true [13, 11, 5, 7, 2, 10, 1, 4, 6, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1708080f0f08090f2f082f0f1f080b370e270f17080b0f0f080e1f1f08170e0c0d080f1708090b0a,
    0x01272f1f09080f0f08091717171f08083709171f17090f09080f270837090c0d080f0f08090b1f17]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2770 : Checked
    (route true [8, 5, 3, 7, 9, 11, 6, 12, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f17082f0e17270927080a2717080c2f1f17080a1f0c0e]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos2899 : Checked
    (route true [5, 3, 8, 9, 4, 7, 12, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c3f270a17091f270b0a1f27170a081f091f3f270a082f090b3f271727080b080f1708090a0c0e08,
    0x011f0f0a2f27170b0e170f090a0c0f1708170a171f170a0817092f0f0a0a]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos3140 : Checked
    (route true [8, 2, 4, 0, 5, 3, 1, 11, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f08270a1f170a0e1f270a0d1f1708170f080a271708270f080a0c271f082717080a0e1f2f0a0d0b,
    0x011f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos3158 : Checked
    (route true [4, 6, 12, 3, 8, 11, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27170a170f0a0e091f1f0a1f27081717080a271f0a0e090d0b1f170a2717082f0a1f170a0e0b080a,
    0x01271f081f2717080a171f081f1708081f17080e0b0927271f0a091f170a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3602 : Checked
    (route true [0, 1, 6, 4, 7, 10, 2, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3722 : Checked
    (route true [8, 7, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos3723 : Checked
    (route true [0, 10, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272f082f0d2f0a270a09]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos4041 : Checked
    (route true [0, 10, 11, 1, 9, 7, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f2f081f0a09270a]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4094 : Checked
    (route true [8, 9, 4, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f17270f08090a270d1f082f37270b2f08270e092f0c173709080b270e]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4447 : Checked
    (route true [5, 2, 3, 1, 0, 11, 7, 2, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09271f090d080f1f093f1f0a0927170a2f270a09080c2f27092f082727090a272f170a091f080c0e,
    0x01372709271f090a2f1f0a170f0a]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4574 : Checked
    (route true [3, 8, 9, 11, 0, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0c0e0a272f0a2f0b271f1f080a1f2f08272708171f08090a0c0e082f2f27080a271f1f080a080d,
    0x012f2f273f17]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos4676 : Checked
    (route true [4, 5, 0, 1, 3, 6, 9, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f1f1f090a171f08271f080a09]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4684 : Checked
    (route true [7, 8, 3, 6, 9, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171709171f09091f0b173709170b1f2f08171709371727090a0d091f1f090b080f172f08090c0d]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos5256 : Checked
    (route true [11, 9, 1, 7, 10, 4, 1, 9, 7, 3, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6,
      7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f173f0d170a2f08092f080d170a370d170f17172f0d172f0d0c0d2f08170a0937080d170a3f0d0b,
    0x0117]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5276 : Checked
    (route true [2, 1, 7, 3, 4, 9, 1, 7, 3, 11, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717270d0d]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos5284 : Checked
    (route true [4, 9, 1, 7, 3, 11, 9, 1, 7, 3, 11, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6,
      7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f0d170f17172f0d172f0d27080b172f0d172f0d27080b0c2f080d170a0937080d170a3f27080d0b,
    0x01170f17172f0d373f0b0c2f080d170a0937080d170a]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos5434 : Checked
    (route true [3, 4, 9, 5, 0, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x092f3f3709270d0a2f0f080e0c2f2f09270e081f0d0a2f270f1f0a2f090c272f17080a08370d0a09,
    0x011f1f17]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos5481 : Checked
    (route true [1, 6, 5, 4, 2, 10, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080c0f270817170a1f090f0f0a1709080c0b3f27090d170f0f08170a0c2737170a2f0f09080c0b0a,
    0x010f17080f0f081f0a370f0a]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos5779 : Checked
    (route true [12, 0, 3, 8, 6, 2, 4, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080f0f080a170f090f0f081f0a080b0f0f080f0a0f0f081f0a0b090f0f08270a0f0f081f0a090c0a,
    0x27080f0f0a081f1f0f0f080e080b37170f090817271709080b091f0f170808170f1f0808090c0f0f,
    0x0117]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5828 : Checked
    (route true [12, 8, 3, 6, 11, 9, 5, 10, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f08090a0c0f0f0f080a0f0f0a17090a1f0f17080a0f17080b0f0f080f0f080a17170a090a0c08,
    0x010f0f080f0f0a0a0f170817090f0f09]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos6251 : Checked
    (route true [10, 9, 7, 6, 4, 13, 5, 3, 9, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f1f2f0b2f0a092f170a1f1f093f27090b2717090a0c09171708270c272f2f1f080b0c2f0a090d]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6403 : Checked
    (route true [9, 11, 6, 12, 3, 0, 2, 4, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x27080e092f1f0e3f171f080e2f3f0a270c2f27080e0d090b1f170a270e27370a270c272f0a0e0b08,
    0x012f17082f270a27]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos6940 : Checked
    (route true [7, 11, 5, 9, 1, 10, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x08171f090a0917270a171f081f2f090a090d173f0a371f27090a2f1737090a271727090a0c0d090b,
    0x0117270a171f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
