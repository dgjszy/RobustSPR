import SPR.N8.Atlas445.Pos004

/-!
# Kernel checks of 728 closed cells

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
theorem tilePos0195 : Checked
    (route true [8, 0, 2, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos0418 : Checked
    (route true [4, 12, 7, 1, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0d0f170b0a0c0827090b271f082f27081f0f080f0a08270e3f090b0e1f270827172f0b080f090b0a,
    0x0f170b2f0e081f2f0b0a1f0927170b1f0a17270b170a0f17080f0f080e2709172708171717080b0e,
    0x0127270b]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos0601 : Checked
    (route true [13, 10, 13, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01170f080f0b]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos0719 : Checked
    (route true [7, 8, 10, 4, 0, 12, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x093f1f090e2717090b3727091f1f090b0c0d372709171f0827090b271f0837091f2f082f090b0d0a,
    0x010f0f081f091717090c2f27080e3f27090b3f1f0a0f1708]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos0960 : Checked
    (route true [3, 8, 9, 6, 11, 12, 3, 9, 13, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x171f08081f172708080b170f0b09271f0b0a2f1f1f0808271f2708080b1f2f08091f170b0a0d080c,
    0x01272f081717081f0b08170a172f081f0b0f17080a1717080f092f0b2f0a0d1f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1294 : Checked
    (route true [11, 12, 7, 9, 10, 1, 4, 13, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080d2f2f27080a3f271f0837093f0c0a0e2f0d081f1f08271f1f08080a091f2f372f092709080e0b,
    0x012f2f0a1f1f081f1f082f0b0a0e2f27]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1443 : Checked
    (route true [10, 11, 2, 13, 5, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x27090a272f080e1f1f082f0a1f0c1f0e0d0927271f0817080b270f080a270f080c2f270a0d2f0e08,
    0x012f270a170e270d2f2727090b2f0c27]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos1958 : Checked
    (route true [11, 0, 8, 9, 10, 11, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f2f081f091f172f1f0e0d3f090827171f09080e0d]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2103 : Checked
    (route true [12, 0, 10, 1, 13, 11, 9, 5, 8, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127170f0b0f17080e2f27080c091727170f0a0b090f170917080e171f1f08090c0a]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos2125 : Checked
    (route true [3, 9, 13, 4, 5, 7, 2, 1, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x170e0b0e0c270f170817090e0f17170e0817091f0b272f0f0e080f0f0817090b0e0c0d080f1f0809,
    0x01171f0f27080e1f0f0b1709170b17172f080827]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2465 : Checked
    (route true [4, 9, 7, 13, 5, 3, 1, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012717170809]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos2623 : Checked
    (route true [7, 10, 1, 9, 13, 4, 12, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09172717080837090e0f27081f09271f2f0827091f1f080d082f090a1f27092717092f0e0a0e0c0d,
    0x0f17081f0e081f091f0f0f08170e1f17080b080f170809170f0f08080f0f08090e0c2f0f27080a27,
    0x0117]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos2804 : Checked
    (route true [12, 10, 2, 1, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0f0f080f0e0817090a271f0f080f0e0817170f08080a2f090c0f0f090f0a170e170f090c0f0908,
    0x012f0f0f08170e0f17080f0f080e27090b082709]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos2866 : Checked
    (route true [12, 10, 1, 11, 12, 6, 3, 8, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1727082737090a0e0f0f083f0b1f0c1f0f1f082f1708081f0c090a2f1717081f27080a2f0c090e08,
    0x01172f080f0f0827090f17080c0a]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos3124 : Checked
    (route true [11, 13, 0, 5, 3, 1, 11, 6, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a17170a2f270a0b2f0e3f170a2717092f0a1f170a0d0b09270f0a2f0e2f0f081f0a3f0d0b080a,
    0x011f2f1f271f080a2f0d1f0d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3283 : Checked
    (route true [12, 5, 2, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos3307 : Checked
    (route true [11, 3, 5, 9, 12, 9, 1, 7, 6, 4, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6,
      7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f080f3f2f08170a0937080b0f173f0d170a093f080f3f2f08170a0937080b0c0d170a090f3f0908,
    0x010f170f173f0d170a09]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3318 : Checked
    (route true [0, 6, 11, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f08270a09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3332 : Checked
    (route true [13, 11, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3426 : Checked
    (route true [0, 5, 9, 12, 3, 11, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6,
      7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f3f09]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos3448 : Checked
    (route true [4, 3, 5, 9, 12, 9, 1, 7, 6, 4, 10, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7,
      4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3708090c0f173f3f0c2f080d170a093f080f173f3f0c2f080d170a3708090c0b0d170a373f0b0809,
    0x010f170f173f3f0c2f080d170a093f080f173f27080d170a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3533 : Checked
    (route true [2, 12, 10, 4, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3809 : Checked
    (route true [5, 10, 11, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f27081717090a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4027 : Checked
    (route true [10, 11, 9, 1, 7, 3, 4, 1, 9, 7, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f17172f0d172f0d27080b172f0d172f0d27080b0c2f080d170a0937080d170a3f27080d]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4130 : Checked
    (route true [3, 1, 9, 13, 4, 12, 7, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f1f2f081f0e0a081f37270e0d270b271f1f080a27270a0c2f0e080d]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos4945 : Checked
    (route true [8, 13, 2, 4, 12, 10, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09080e1f270f080b1f17090a1f170a080e0d0c0b1f1f0e170f091f0f08170a171709270a0e0c0b0a,
    0x0f081f0a0f0f091f0a0e0d0c170f08270a0f0f080f0a0f0f090f0f080a0e1f17091f0f081f0a1717,
    0x011f1709270f0817]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos5460 : Checked
    (route true [5, 4, 3, 8, 6, 2, 5, 4, 3, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127271f082f080e1f1f08093f170a1709270b0a2f1f09372f0b0a08]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos5488 : Checked
    (route true [13, 12, 4, 2, 10, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0e0d0f0f08170a0f0f0a1717080f0f080a0f0f0a090e0d0b0c0f0f0a1f2708172f0b1f0a0b0c0a,
    0x010f0f090f1f080b0f1f081727081717080f0f08]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos5496 : Checked
    (route true [0, 1, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f0a0f0817170a0f0f080f0e0b0f090f080b1f2f0e0a]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos5680 : Checked
    (route true [0, 11, 6, 9, 5, 10, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f0f08170a0b17080a171f091f1708171f08090b17170908372f17081f1f08090b1f080a0c0d0b,
    0x01271f0a270a170f092f0f080a3f1f17090b1708]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6172 : Checked
    (route true [2, 0, 12, 3, 1, 11, 6, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0117270b1f0a2f170a0e1f2717080b2f17080a172f0b08172f090e0c]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos6331 : Checked
    (route true [3, 0, 9, 11, 1, 12, 3, 7, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0137372f090e2f0b371f0b2f27082f0c0e27370a371f1f080a370b0e090d]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos6665 : Checked
    (route true [11, 7, 10, 1, 9, 4, 6, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011717080f0f081f0b270e0a2727081f2f081f27092f082f0f0f080a090c0a171f0f080a0e0d]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos6717 : Checked
    (route true [4, 12, 3, 1, 0, 2, 4, 5, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f0b271f091f0b27370b2f1f09092f270a0b080a272f092f08270b270e1f1f0927081f27080b0a0e,
    0x013f2f093f272f0a0d27273f1f0b0c0d0908]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos6787 : Checked
    (route true [4, 13, 12, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f27090f0f08270a27080f0f08270b0f0f0a0f0f08170a090f0f08270a0c0e0d0b1f2f17080b0a08,
    0x171f090a0f0f0a0f27090a0f0f080f1708090f0f090f0f090f0f090a080f1f090c0d3727090a090b,
    0x010f0f170909]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos6878 : Checked
    (route true [12, 10, 7, 1, 9, 11, 13, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x01170f0f08090f0f090f0f080f2708090e0a0f0f1709090f17091f1f09090a0c]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
