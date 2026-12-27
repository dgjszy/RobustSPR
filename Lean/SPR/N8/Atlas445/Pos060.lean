import SPR.N8.Atlas445.Pos054

/-!
# Kernel checks of 724 closed cells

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
theorem tilePos0231 : Checked
    (route true [8, 9, 5, 1, 11, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos0354 : Checked
    (route true [1, 3, 11, 13, 9, 7, 5, 1, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01172f08270a]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos0619 : Checked
    (route true [12, 9, 8, 10, 6, 12, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f080b0f27082f0f08080f170b17270f080b080d27170f080b0a1f1f081f080c1f170817080e090b,
    0x011f271708092f1f]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos0729 : Checked
    (route true [1, 6, 5, 4, 9, 10, 13, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0117270f09080f0f080b270a]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos0871 : Checked
    (route true [3, 2, 1, 7, 11, 9, 7, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x092f270b27370b0a080c1f170a17270b2f0a092f0f082f0f080b170f090a0827271f27080b090c0d,
    0x010f0f091717090a1f0f091f0f090a081f1f0a271f2f080a]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos0906 : Checked
    (route true [1, 3, 0, 4, 9, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x09271f090c3f2f0a1f1f0a091f37090c0d0e1f17091f17090a371f091f17090a0d1f17083f0a0c0a,
    0x01170f09170f090a2f1f090c1727082f0a1f170a090d17170a0f0f0a]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos0939 : Checked
    (route true [4, 8, 9, 0, 12, 10, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f1f092717082f09171709082f17080a171f091f0a1f1f09170a09172709080d0b]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1391 : Checked
    (route true [4, 8, 12, 0, 3, 9, 13, 11, 7, 12, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f170e2709080b270f091f17080f0908170f090f0f0e1f0c2f09080b0a17170827092717090a0e,
    0x011f17091f2708170c0f17080908]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos1818 : Checked
    (route true [1, 10, 0, 5, 4, 9, 1, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09270b170f08082f2f090d0c1f0f0817081727080f0f080a17091f0f09082f1f1708081f080d0c0a,
    0x010f0f080f270817]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos2431 : Checked
    (route true [10, 1, 9, 11, 6, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170809370d2f1f080e0a2f27081f27093709372f09080a0f27090e0c2f2f2f091f0e0a0817370a0d,
    0x01371f2f0a17]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos2602 : Checked
    (route true [6, 4, 5, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f270f080b1f2f090a170e09]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2640 : Checked
    (route true [12, 3, 8, 0, 2, 13, 4, 12, 7, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170b17091f0f1f080a27090e3f270e1f091f2f17093f0e080f1f08090a1f1f090f1f0827090a0e0c,
    0x010f1708]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2999 : Checked
    (route true [3, 9, 1, 4, 0, 12, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f080f27080f09170f090f09080f2f0817091f1709080d0c]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos3155 : Checked
    (route true [4, 6, 5, 3, 8, 11, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x270d17170a1f0f082f0a2f0e1f1f081f27080a17170a0e271f17080a2f0e081f370a270e0d0b090a,
    0x01170f170a270b270e09]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos3190 : Checked
    (route true [10, 9, 13, 4, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f080a172f091f2f1f0827080d0b1f1f082727090b0a271f082708271f090a090e1f171709090c0d,
    0x01270f09170f090a170f09092f1f092f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos3203 : Checked
    (route true [8, 4, 6, 3, 5, 5, 9, 1, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f27092f0b2f082f27092f0b2f080a2708]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3211 : Checked
    (route true [12, 9, 1, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos3260 : Checked
    (route true [1, 0, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f0f2709270b2f082f0a092f271f08090b0d2f1f092f0827090a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3506 : Checked
    (route true [12, 9, 1, 7, 5, 9, 12, 10, 11, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5,
      9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3571 : Checked
    (route true [13, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos3742 : Checked
    (route true [10, 4, 9, 1, 7, 10, 4, 1, 9, 1, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f080d170a093f080f173f0d170a093f080b0c0d170a093f270a080d170a173f2f082f0d2f08090d,
    0x01170f170f173f2f080d170a093f080f173f0d170a093f080b0f173f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos3885 : Checked
    (route true [10, 4, 9, 7, 1, 11, 3, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f080b2f080f3f092f080f172f0d092f080b2f080c0d170a090f2f09080d170a3f2f08270d2f080d,
    0x01170f170f3f092f080f172f0d09]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos3994 : Checked
    (route true [0, 3, 4, 1, 9, 7, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f272f08270d270a092f0a]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4126 : Checked
    (route true [9, 13, 11, 5, 7, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080e1f270a082f2f08270d2f2708080b273f0a171f0a0817170817080d371f1f08081717080d0b09,
    0x012f2f08372f1f080a0c1f17080d2717]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos4172 : Checked
    (route true [1, 7, 2, 4, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c0d1727082709270b272f092f0b270c0a1717270909272f1727090d09081f172708090a1f0c0d0b,
    0x012f171f0909171f092f2f0909083f0c172709271717090908170c0a17172709092f0a17]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos4401 : Checked
    (route true [3, 1, 0, 9, 4, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f27092f090a]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4460 : Checked
    (route true [10, 9, 1, 7, 11, 7, 2, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f09270a2f171709090c172708170a0f0f092f0a0837170a0c0d]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4937 : Checked
    (route true [11, 12, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0917170a17090a0c0f17270a17270a270b090c0f0f08270f08270f080a2f270927170a0b090c0a0e,
    0x012f2f17]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos5052 : Checked
    (route true [12, 10, 11, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3,
      9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a093f080b0f173f0d2f08170a0937080f173f2f080d170a093f080b0c0d170a093f1f0a080d170a,
    0x01170f170f173f0d2f08170a0937080f173f2f080d17]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos5314 : Checked
    (route true [4, 9, 1, 7, 3, 4, 9, 1, 7, 3, 4, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f0d170f17172f0d172f0d27080b172f0d172f0d27080b0c2f080d170a0937080d170a3f27080d0b,
    0x01170f17172f0d172f0d0c27080d170a0937080d170a]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos6205 : Checked
    (route true [2, 5, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011727092f272f0909081f0a27172709080c]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos6474 : Checked
    (route true [4, 1, 5, 10, 7, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0b1f2f08171f092f1f170a092f0c0b090d083f37270a091f171f0909172f09171f093f0a090b080a,
    0x010f1f092f271f0a0b091f1f2f09091f1f0a2f1f0a1f17082f0a0e09]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos6490 : Checked
    (route true [4, 13, 5, 3, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f090b37170b27170f081f0b0a1f2717080a0c0e2f3727370a1f0c0e0a0d2f1f2f1f0b0d0e0b0809,
    0x01272f08270f1f081f0b0a3f1f1f2708091f0c0a0d27]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos6799 : Checked
    (route true [2, 3, 8, 0, 4, 5, 9, 1, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x010f1f08370a1f1f0a171709080e0f17090f17090a171f0a0c372f0a1727090827270a0c0e0d]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6853 : Checked
    (route true [4, 7, 10, 1, 9, 11, 6, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x1f170f080a0e170f081f17082f08091f27092f1f17080b091f1708272f0909080a371f2f090a0e0d,
    0x01271f0f08090f0f08170f0809170f0f0809080a]) (n := 100)
  decide +kernel

/-- 54 leaves below the indicated path. -/
theorem tilePos6887 : Checked
    (route true [4, 13, 12, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f08170f0f080a090e17170f0f080a090f0f0f0a090f17170a090a0f0f080f0f080a0c0e0d0b080a,
    0x270a090f170a0f0f090f0f090a0f0f090f0f0f08090a0f1f0a0c0d090b270f08170f080a0f170a17,
    0x01170f0f080f0f08171f0a0a0e270f0f080f0b080b09170f080f0f08]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
