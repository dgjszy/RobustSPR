import SPR.N8.Atlas445.Pos067

/-!
# Kernel checks of 797 closed cells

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

/-- 32 leaves below the indicated path. -/
theorem tilePos0289 : Checked
    (route true [2, 8, 6, 12, 4, 3, 2, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x2f0c17080e1f17080f0c1708170e0c272717270c08091737170d090e171f1709170809170e0c0d0b,
    0x01370f0e1f0c170f08170e1f0c0d37271f0f0b08091f1708]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos0303 : Checked
    (route true [2, 1, 3, 5, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0117171f0808170e17092f08271717080b170e1f080c]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos0493 : Checked
    (route true [2, 7, 12, 8, 10, 4, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f1f092f0b371f090c2f1f0b0b37170f08091f0e2f0c1f27082f090b0e]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos0722 : Checked
    (route true [2, 4, 0, 8, 10, 11, 0, 12, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01371f09271f0b1f170837090e0b271f0827090f1708270b2f2f08171708090e0b0d]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos0930 : Checked
    (route true [8, 7, 6, 11, 7, 9, 1, 5, 10, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01171f08171f083f170809372f080a0b3737090a]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos1140 : Checked
    (route true [2, 5, 1, 0, 11, 9, 1, 5, 0, 4, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1,
      0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1150 : Checked
    (route true [12, 1, 0, 2, 5, 0, 1, 11, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0,
      5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos1239 : Checked
    (route true [5, 7, 1, 3, 4, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2708370937171708170e082f090a171f09170f081f090a2f0c0c1717090e]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos1246 : Checked
    (route true [0, 2, 1, 10, 4, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x17091f0d090b272709171f091f0c2708270d270e271f08090b0a171f2708090c3708271f090d270e,
    0x013f1f1708092f2f17080b270d27082f17080c3f0e1f17080d271f08]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos1718 : Checked
    (route true [0, 5, 2, 10, 1, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f170e2f0f080a170f090f0a270f091f0a0b0c0f09]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos1860 : Checked
    (route true [7, 5, 10, 1, 9, 12, 6, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f17170b170b0a0e3f171f0b170b0a2f2f092709170b2f171f08170a1709081f170b17090b0a0e0c,
    0x011f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos1975 : Checked
    (route true [3, 12, 4, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f2f0827090d3709]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos2481 : Checked
    (route true [12, 10, 1, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09081f1f090c2f2f080e1f1f082709270e0a172f3f0d0b1f1f0809170f090c2f0e170f090a1f0808,
    0x011f270827092f2f091f2708]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos2745 : Checked
    (route true [9, 7, 5, 10, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e1f17092727080a2f2f080e08271709271f0908271f080e0d0b272f081f270827090b092717090c,
    0x01171709171709081717080e170f092f0a2f2f08]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3119 : Checked
    (route true [2, 1, 4, 6, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f090c1717090e0f1f091f17081727081f0a090b37081f0e270c082f271f0a1f170a0809170e0d0b,
    0x011727091f081f27081f2708091f27091f1f09090817]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3176 : Checked
    (route true [12, 3, 5, 9, 7, 1, 6, 4, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos3849 : Checked
    (route true [4, 5, 5, 3, 7, 2, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012727090f27091f080f0a171f2717270d1f17270d090b27172f0d0b0a092f080e0d2708090e]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3883 : Checked
    (route true [2, 7, 1, 11, 3, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117172f0d0d]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos4173 : Checked
    (route true [8, 7, 2, 4, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f170a091f0d17172f08091737090a370d0b270c]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4195 : Checked
    (route true [2, 11, 13, 5, 10, 1, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127170a1f170a0b2f1f0a2f270a2f080b0d1f1f0a2727080b092f270a3f2f0a0b37270a0908]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos4260 : Checked
    (route true [9, 4, 13, 12, 1, 10, 0, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f2f093f090a]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4408 : Checked
    (route true [12, 10, 1, 0, 2, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f090a0f0f0a0f0f090a0e1f170a0f0f08090f0f0a27090a1f0f0a0f0f0809170f091f090a0e0c,
    0x011f0f09]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4618 : Checked
    (route true [12, 1, 3, 6, 9, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a370b0e0c171708272f0827090a2f27091f27082f2f08081f1f080d2f37080b3f3708090a0c08,
    0x011727081709172f1f090a1f1f082f2f3f080d37]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4794 : Checked
    (route true [12, 3, 8, 2, 4, 0, 5, 8, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f090a0c2f17170a091f17080c0e1f17170809171708172708090a1f1f17080a0c271f1f080a0e08,
    0x012f17091717081f090a1f170817]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos5035 : Checked
    (route true [12, 10, 11, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f080b0f173f2f080d170a093f080f173f3f0c2f080d170a093f080b0c0d170a093f270a080d170a,
    0x01170f170f173f2f080d170a093f080f173f3f0c2f080d170a09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5061 : Checked
    (route true [8, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5225 : Checked
    (route true [12, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos5435 : Checked
    (route true [10, 4, 9, 5, 0, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f081f1f170f0917080c0a1f0d270e1717081f0f0f080a170f090e0c17170f080a082f0d090a]) (n := 100)
  decide +kernel

/-- 50 leaves below the indicated path. -/
theorem tilePos5492 : Checked
    (route true [8, 3, 6, 12, 4, 9, 10, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a09080a1f0f0f080917270a0f0f0a0f0f0a0f170a080f1f0a0d0c0b0f170a17170a08090a080d0c,
    0x0a0f1f0f1708080a170f0a0f0f080f0f080a080f0f0a090a0817170917270a1f0f0909173f0a0f0f,
    0x010f270f090a1717270a0a08370f090f0f0a0f09]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5608 : Checked
    (route true [4, 6, 5, 3, 8, 11, 0, 5, 3, 1, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b091717090f0f081f0f09090b2f1f0f090927170e270f090f0f080e090b0d0f170f080b170e080a,
    0x01271f17092f0f0e08171709170f080f0e08]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos5678 : Checked
    (route true [11, 13, 2, 5, 10, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c0e0d2f170827170a0e2f080a0b2f170f0a2f080f0f08170a1f093f1f09080d2727081f080a0b09,
    0x01271f09170a0f0f090f0f08170a0e170f08170a1f081f0f081f0a170f0a1727091f0a09]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos6129 : Checked
    (route true [7, 2, 4, 5, 10, 7, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x011f27092f2f0909270b]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos6145 : Checked
    (route true [10, 2, 7, 10, 11, 12, 3, 8]) := by
  apply checked (s := stream [
    0x1f170f0b091f080a173f0a170b17170a2f0b0f0f08270a0908171f0f0b090f0b171709080a0d0c09,
    0x0a0c3f170a1f0f170a0f170a270b08091f2f0b0a0c0d27270a0f170a170b170f08370a17170a0908,
    0x011f0f0a170f0f0a1f1f0a08091f1708]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos6637 : Checked
    (route true [8, 3, 12, 7, 2, 4, 13, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x171f27082f0c09172f0d0b0809271727091f2f090b1f1f27082f0a092727082f270b0e0b08090a0c,
    0x011f270827081f0b2f2f1f0a1727080b090a1737270b]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos6687 : Checked
    (route true [0, 2, 4, 5, 10, 7, 1, 9, 4, 13, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0c17170a170f0a17170a0b0c092f1f2f090a2727171f0a0b090c1f2f0a1f170a1f2f0a0b0c090e0d,
    0x17170a09171708270b1727091f0f0f080a0b0c0f0f0a0f0f0a0b090e1f3f0a17170a1f171f080a0b,
    0x01170f0a170f0a1f1f090b0c]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos6919 : Checked
    (route true [1, 7, 2, 11, 5, 1, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x1f27090a0c0d0f0f0a170b0f0f082f0a1f0b0c370f0f080a1f0b0f17090f0f090a171f080b0c0d0b,
    0x01170f090f17080a171f090f0f090a0c1717090f170809170f090a1717091f270908]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
