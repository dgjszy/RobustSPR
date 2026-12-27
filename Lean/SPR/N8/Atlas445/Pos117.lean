import SPR.N8.Atlas445.Pos111

/-!
# Kernel checks of 813 closed cells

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
theorem tilePos0080 : Checked
    (route true [9, 4, 5, 1, 0, 2, 4, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0269 : Checked
    (route true [7, 1, 2, 4, 5, 0, 1, 5, 0, 1, 1, 0, 1, 5, 9, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos0772 : Checked
    (route true [0, 4, 9, 8, 12, 10, 7, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x170b0f1f080f1f080b0e0d080c37171708171708080c0a0f1708170a091f17370f0b0c1709080b0d,
    0x010f0f08271f0b08171f080a0f0f080f0a0917172f080827090b1f170b1f170a17170b27090f0f08]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos1448 : Checked
    (route true [6, 2, 12, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f17081f0d371708271709270c1f1f080d0f0f091f0d080b270e09171f090c]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos1830 : Checked
    (route true [2, 5, 6, 4, 8, 10, 0, 12, 4, 9, 1, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x091f0f0e271f0e0d0c081f1f081f1f081f1f08271f080a0e0c271708372f0f08082717080a0c090b,
    0x011f1f08171708171708170f080a0c0e371f0a092f1f081f170a27080e371f0a090d2f17]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos2131 : Checked
    (route true [6, 4, 5, 0, 9, 1, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f080f0f08091f0e170f090f0e1f090a0f080f0f090f0f0809170e0f080b]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos2272 : Checked
    (route true [3, 8, 4, 13, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171f1f171f08170b08171717170f08080a0827171f08270b080c0d090e]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos2307 : Checked
    (route true [13, 10, 5, 4, 13, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f27170a27090a170b]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos3027 : Checked
    (route true [11, 7, 5, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a080d1f1f0a1f1f0a1f1f0a171f08171f080a0e0c0817170a171f0a080d0b1f1f081f1f0a08090a,
    0x011727171f0808270d0a0f2f0a092f170a271f0a171f082f0a0e0817170a1f1f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos3044 : Checked
    (route true [1, 9, 4, 7, 12, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f170827270f090a08]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos3075 : Checked
    (route true [2, 1, 4, 13, 5, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27080a1717081f092f1717081f090e0a0c273f0a171f0a1f270a090c081f1717080a1f2f09080d0b,
    0x011717081717080a2717092717090a0c27270a3f372f0a0e0c081f270a1f1f09080d17170817]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos3089 : Checked
    (route true [9, 11, 6, 12, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171708270e1f17080b1f1f1f080a170f1f080a171f17080a080e1727082f1f08080b09]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3215 : Checked
    (route true [12, 3, 2, 8, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f170b]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3731 : Checked
    (route true [8, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f082708]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos3977 : Checked
    (route true [3, 8, 0, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0d0f0f09272f0a0a171f08170f090a0e1717090f170a1f090a1717090f17090a0e0c172f0a0d08,
    0x011f2f08271f080f090a0f1709171f0a1f090a0f17093f17090a0e0c1f2f1f09]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4177 : Checked
    (route true [5, 1, 10, 0, 9, 4, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a17170a2f1f081f2f080a0b2f1f081f27090a08090f1f090c2f0f1f092f0f080a170c1708090e0a,
    0x011f1f2f09091717]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4191 : Checked
    (route true [9, 11, 6, 5, 10, 1, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171f0a0b2f2f0a27270a3f1f1f080a2f080c0b0d37270a081f0f080e27270a2f2f0a0b2f2f0a0809,
    0x012f270a]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos4238 : Checked
    (route true [2, 11, 5, 10, 1, 7, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x272f0827082f0c1f2f080a0b090d1f27081f0a37270a091f27092f0c272f080a2f27093f0a090b08,
    0x0117170a2f0b27172f08170a0b272f08270c]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4491 : Checked
    (route true [1, 7, 11, 7, 2, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170f090f0f090a1f0f090f0f090a080c0d0b1717090f1708370a170f0a0f0f090f17080a0c0d0b0a,
    0x01170f09270a170f0a0f0f090f17080a0c0f0f080f0a0f0f0809]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos4498 : Checked
    (route true [7, 5, 8, 3, 11, 0, 9, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a080b0d090f1f090e0a171f0f082f0b090f0e1f3f0a2f17082f17080a17270908091f0f080e0a0c,
    0x011727170f08090a170e2717081727090a171f0a081f170a0f0f082f0a0b1f270a1f2f0a1717]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos4548 : Checked
    (route true [0, 5, 10, 1, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137270a271f092717080a0c]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos5032 : Checked
    (route true [5, 3, 11, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f2f0d2f082f0d2f0809]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos5058 : Checked
    (route true [3, 11, 9, 1, 7, 10, 11, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d170a2f080937080f173f0d2f08170a0937080b0c0d170a09370f0a080d170a173f270d2f08090d,
    0x01170f170f17370d170a2f080937080f173f0d2f08170a0937080b0f1737]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5184 : Checked
    (route true [0, 4, 10, 9, 1, 7, 3, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f0809]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5300 : Checked
    (route true [2, 1, 0, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos5525 : Checked
    (route true [4, 5, 7, 3, 1, 9, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f2f080f1f0809171f08372f27090b08270f09090a171708171708090e]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos5736 : Checked
    (route true [9, 4, 5, 7, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x092f27090a0e0d0f0f091f17090a1f17090f27081f09170f081f090e0a0d09172f08171709090b08,
    0x090a0f17090f0f0817090a09171f090b0f27080f0f090a170f081717090a0e0f17092727090a1717,
    0x011727081717]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos5972 : Checked
    (route true [7, 6, 9, 1, 10, 4, 13, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01272f1f1f091f0b080a3f1f37093f271f0b090a08172f080c0d2f0b]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos6459 : Checked
    (route true [10, 0, 2, 4, 1, 5, 3, 7, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f2f0937270a0e3f1f0a1f1f081717080a0e092f270a171709270a2717083f0a2f17080c0e090d]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6467 : Checked
    (route true [12, 0, 9, 11, 1, 5, 3, 7, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x170a270b1f17091f0b271f081f17080a0c0e0f17081f0a270f0a1f17090f17080a0c0e09271f090b,
    0x011f]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos6558 : Checked
    (route true [9, 13, 11, 12, 3, 1, 0, 2, 11, 5, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f2f270b09270b2f2f270b09272709270b2f1f1f0a09172f090c0d2727090b0908]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos6601 : Checked
    (route true [8, 0, 11, 2, 12, 1, 10, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01271f0a271f1f0a091f27080d2f1f0a0a0b]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos6674 : Checked
    (route true [1, 3, 5, 7, 2, 4, 13, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x170a2f1f0a3f1f0b0e0c1f1f0a0908270b171f081f0a1f0b27170a1f0a172708092f17090b080a0c,
    0x012f1f170b0a2f1f0b1f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos6776 : Checked
    (route true [3, 9, 0, 11, 13, 5, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x080b0f17090a0f0f09170a080e170f091f0b0f17091f1f090b1f2f0b0a171f0b1f0f080a080e0d0c,
    0x0117270b0f0f080a1f0f0b171f0b1f0f080a17170b080e0d0f0f08170b27170f]) (n := 100)
  decide +kernel

/-- 58 leaves below the indicated path. -/
theorem tilePos6880 : Checked
    (route true [2, 4, 6, 12, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f081f0f080a0e1f0f080f17090a0c0d0b0917270917271708091727091f17081717080a090d0b08,
    0x171f090c0d0f0f080f17090a0f0f0f080a0e170f0f08090c0f0f080f0f080b0f0f080f17090b0a0f,
    0x0117170a0f0f08170f080a2f27170f080a090f0f0a0c0d0b170f08370a0f17091f0f080a]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos6932 : Checked
    (route true [5, 8, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x170b0a0b090a271f0b37270a27370a2f0b0b0a081f1f1f081f1f081f2f080b272f1f080b080a090c,
    0x01371f0b1f37270a2727]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
