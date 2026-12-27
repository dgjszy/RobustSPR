import SPR.N8.Atlas445.Pos181

/-!
# Kernel checks of 807 closed cells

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
theorem tilePos0084 : Checked
    (route true [8, 0, 2, 4, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0219 : Checked
    (route true [7, 9, 4, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3,
      2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 59 leaves below the indicated path. -/
theorem tilePos0221 : Checked
    (route true [9, 11, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3,
      2, 1]) := by
  apply checked (s := stream [
    0x0f0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0c0d0908,
    0x0f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0f0f0f0f0f09090f0f0f09090a0f0f0f09090f,
    0x010f0f0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080f0f0f0f0f0909]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos0428 : Checked
    (route true [6, 9, 11, 5, 8, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f1f0917081f2f092f0b2f1f2708090d172709270a080b2f0e]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos0568 : Checked
    (route true [11, 13, 12, 9, 8, 3, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0c090e0d1f0f08170f08170b1f170f080b0c0e1f17082f0f0e1f0b1f0f08170f080b0c0e0d0a0809,
    0x171f080e27172f0f0f0817090c0e0a1727081f27170f0b08090e17171f080c27172708170f0f0808,
    0x0117]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos0671 : Checked
    (route true [11, 0, 3, 2, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f2f27170b371f0b0d1f0a0c1f0b082f09]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos0733 : Checked
    (route true [7, 9, 10, 8, 6, 5, 4, 9, 10, 13, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01172f081709370b]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos0880 : Checked
    (route true [5, 1, 3, 4, 9, 0, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f17081f0a271708092f17090c1f2f090e271f090a273f0b2f093f0e1f1f080a08]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos0946 : Checked
    (route true [4, 5, 3, 9, 13, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1f170827092f0a370c0e271f082f093f0a1f17080c082727083f08170c0d1f2708091727080a0b0e,
    0x012727081f0b372f1f08091f0d271f082f0809271f080a2f]) (n := 100)
  decide +kernel

/-- 70 leaves below the indicated path. -/
theorem tilePos1194 : Checked
    (route true [11, 2, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0c0d08090a0d0809,
    0x0f090f0f0f09090f0f0f09090a0c0d080a0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f0909,
    0x0f09090a0c0d080f0f0f0f090f0f0f09090f0f0f09090a0c0d080a0c0d08090f0f0f0f0f090f0f0f,
    0x010f0f0f0f0f0f0f0f090f0f0f0f090f0f090f0f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos1260 : Checked
    (route true [5, 0, 2, 1, 10, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271f09]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos1558 : Checked
    (route true [11, 12, 8, 0, 2, 10, 13, 4, 5, 7, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x011727082f0b2f09272f2f0b083f090a271f09172f080b2f270927272f08080b0a0e]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos1598 : Checked
    (route true [7, 3, 13, 2, 11, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127271727080e0c1f27081f27082f0a2f0b0c0d1f2f0d273f170b0a373f1f0a1f0b0e0d0c09]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos1862 : Checked
    (route true [8, 9, 12, 6, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171f080f0b371f1717170b0a09170b0e2f2f170b0827172708171f08270e0a090e1727080b0c0d]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos1974 : Checked
    (route true [13, 10, 5, 4, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01272f1f09082f0d1727080a170b]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos2024 : Checked
    (route true [3, 2, 13, 11, 5, 7, 1, 3, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f1f0f0f080e0c0817091709]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos2142 : Checked
    (route true [12, 7, 9, 1, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x170f17080f0f080f17080e1f090c0f0f090b080f1f080917271709082f090f0f08170917090b0e0c,
    0x011f0f1f080e1709]) (n := 100)
  decide +kernel

/-- 51 leaves below the indicated path. -/
theorem tilePos2181 : Checked
    (route true [6, 3, 11, 5, 7, 2, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e0817090b0c0d1f0908270f17081f1f0f0f080b0e27170f0f080b0f0f080a0e0d0c1f09080f090a,
    0x0f0b0817090b0c0f27270a081709170b0f2f080f1f0827170b0e2f0917170e17090a080f0f0f0f08,
    0x0127370f0f080a170b1f1f170b0f1f080a2f09080f27]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos2538 : Checked
    (route true [6, 11, 7, 3, 5, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f082f092727081f17080908270e1f17082f090a]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos2722 : Checked
    (route true [4, 6, 5, 3, 8, 9, 11, 0, 12, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f2708270e09171f091f080a]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2773 : Checked
    (route true [4, 13, 12, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f2f272f2f080b0e1f0c090e271f27271f080b090e0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3972 : Checked
    (route true [2, 1, 7, 10, 5, 9, 1, 0, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4038 : Checked
    (route true [3, 11, 9, 1, 7, 3, 11, 1, 9, 7, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0d092f080b2f080f3f092f080f172f0d092f080b2f080c0d170a093f080d170a3f270d2f080d,
    0x01170f170f3f092f080f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos4139 : Checked
    (route true [0, 10, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1708271f0927080b091f0e0a273f2f0a091f271708090a170e0c1727091727090a1727090c170e0d,
    0x0137372f0a0b270e2f270a2f270a271f090827270a0d0b09270e172709270827]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4213 : Checked
    (route true [9, 11, 13, 12, 3, 8, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f0a3709170b272f170b0c1f1f0a270b272709270b1f2f092f0b0e0c0d271f170a1f0b0d093f0b08,
    0x012f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos4550 : Checked
    (route true [0, 12, 10, 1, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d271f08370a1f1f0a081f1f0a27080d0b2f17081f170a0b092717092f082f1f0827080b37090a0c,
    0x011f170a2f1f0a0b2f1f0809170f082f0b17090a2f270a2f1709081f1f0a]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos4826 : Checked
    (route true [3, 2, 1, 6, 11, 5, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17081f081f17080a2f1709090c082737270a2f081f0d2727091f17090927170908370d0c0e27080d,
    0x01170f0a1f17081709270f090a0e2f170a271f091f1f080a1f1708170a090e0c37170a2f0927]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4849 : Checked
    (route true [10, 9, 1, 6, 11, 12, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x370827090f17081f0a171709271f09170f09090e0c0f0f080f0a1709171708270a171708090c080d,
    0x01171708]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos4950 : Checked
    (route true [3, 1, 13, 9, 4, 12, 10, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a080f1f081f0927170917170a080f1708090a1f270f1f0a090e2f0d271f0a2f1f0a090a080d0c,
    0x080a170f1f080a170f081717090a080d0f1f0f090a0f0f080f0a0f090a1f1f171f090a0e2f17093f,
    0x010f0f080f17]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5312 : Checked
    (route true [0, 3, 4, 9, 1, 7, 3, 4, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x010f272f0809270a]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5454 : Checked
    (route true [7, 5, 4, 9, 7, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080c0b0f270f270a090b0d2f27090f2f0a0f1717080a27090b27171f0f08270f08090b0a0d0c090a,
    0x01170f091f370a0f1f17080a2f0f1f090a1717081f2f090a]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos5688 : Checked
    (route true [10, 1, 11, 13, 9, 5, 10, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f270a1f1f081f1f080a0c272f0a081717081f0a2f080a]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos5759 : Checked
    (route true [11, 9, 12, 8, 0, 10, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0c0d170f081f17080a0f17080f0f090a170f08170f080a0c0d080f0f0f080a370f17080a08090b,
    0x1f0f082f0a08170f081f17080a090f0f0f080a0f0f080f0f090a0c0f0f08270f090a171709271f09,
    0x011f170f080a170f081f0a0a]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6074 : Checked
    (route true [9, 13, 11, 5, 0, 10, 1, 2, 4, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x27082f0e090d2f2f17080b08171f08171f08170b3f170b1f1f0b0c171708270b372f0b0c0d08090b,
    0x011f0f08372f090917170a17]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos6246 : Checked
    (route true [8, 4, 6, 5, 3, 9, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f370c27271f17080b09271f370b2f081f0e090c172f17082f0c090d0b1f172f090b0a270e]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos6511 : Checked
    (route true [4, 5, 3, 7, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f090a170b0927270b1f2f092f1f3f090a0e271727090a271727090a0e1f27080c0d2f37090b0908,
    0x012f2717]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
