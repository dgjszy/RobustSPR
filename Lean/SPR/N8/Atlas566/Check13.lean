import SPR.N8.Atlas566.Check06

/-!
# Kernel checks for 996 leaves

The reverse paths use Route. Each node starts with its number of
contractions in the high five bits. The low three bits encode a split
along p, e, u, σ, X, I, M or the final empty-cell test, in that order.
-/

namespace SPR.N8.Atlas566

open Bounds566

set_option Elab.async false
set_option maxRecDepth 5000

-- Each proof decodes the path and checks up to 220 dyadic passes.
set_option maxHeartbeats 40000000

/-- 84 leaves below this path. -/
theorem tile0004 : Checked
    (route [8, 11, 2, 6, 8, 0, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0f0d0d170c0f0a0f0f09170a0f0b0f0c080b091717090b0c0f0d170f1f091f0c1f0a090f0f0c0c08,
    0x0f0b170c0f0a080f170f0d0f0a0d0f0f0d0a0f0f0a170f0c170a0b090f170b0f0a17080c0f0f0f0d,
    0x0a0f0a0d080b0c090f0f0f0f0c090f0a080f0f0817170f0c0f0a0d090f0b0c0f0b0b0f0f0d0f0f09,
    0x0f0a0d080f0f170f0d0f0a0d080f1f0f0a0d0f1f0f0a0d090f0f0f0f0d0d080f0a170f17080f0d0f,
    0x010f0f17170f0d0c]) (n := 45)
  decide +kernel

/-- 40 leaves below this path. -/
theorem tile0051 : Checked
    (route [11, 3, 11, 12, 11, 6, 3, 1, 10, 1, 9, 8, 7, 2, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c090e0b170f0d0f0a0f0d0a0c0d0f271f0d0d1717170f0d0c0b081f0f0f0f0d080f0a0f0d0d0a09,
    0x010f0f170d081f0f170827090b170f0d0f0d0a370f0f0f0d0d171f0a0817170f0f080a0c170f1f0a]) (n := 45)
  decide +kernel

/-- 2 leaves below this path. -/
theorem tile0082 : Checked
    (route [4, 1, 3, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f0f0c]) (n := 45)
  decide +kernel

/-- 73 leaves below this path. -/
theorem tile0096 : Checked
    (route [1, 10, 2, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0c0b1f17091f0f0d170927170c0a170f0c170d170f0a090c0b090f0f09170b170c0f0f0b090f0c0c,
    0x0d1f0f0f0c0a0f0f0a0c1f0f0c0917170f0c170f0c0f0a0a0b1f170b0c170f0c1f0c09170d0f0d0d,
    0x0d1f270a0c0b1717170f0d0a0b090f0f0a17170c170d17170c0f0a0f0d0a0b1717170a0b090c170d,
    0x011f170c170f0c090f0f0a1709170f170c0a1f090c0f0f091717]) (n := 45)
  decide +kernel

/-- 9 leaves below this path. -/
theorem tile0134 : Checked
    (route [4, 13, 3, 8, 5, 10, 8, 9, 6, 0, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x010f17170b0f0c0e170d17080f0c0f0c0f0d]) (n := 45)
  decide +kernel

/-- 71 leaves below this path. -/
theorem tile0365 : Checked
    (route [2, 3, 1, 7, 1, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x170b0c0e170f1708171708170c17170c0e0d0e170c0b0c0c170f0c0f0d170f0e0f0c0d170f0d0c0d,
    0x170f0f080c171708170f080c0b0f0f081708170f080f0f080c0b090c0e0d0b1f0f0c0f0f0c17090f,
    0x0c080f0f0c1f0f0f090c0f170c0f0f0a09170c170f0f090a0f0c080b0e170f17080c170f0f080c09,
    0x01171f0f17170f091f080c0b0c0d0f1f0c0f0f0f0f08]) (n := 45)
  decide +kernel

/-- 51 leaves below this path. -/
theorem tile0386 : Checked
    (route [9, 8, 3, 6, 5, 13, 12, 4, 0, 3, 8, 10, 11, 9, 6, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x270f0f0c1f090c170f0c1f170c17170c1f09170f08170c0c0d0e0b080f17170b170c0e1708170c0c,
    0x17170c17170c0b170f0f0c170f0c0a0e0f17170c0e0917170f08170c0e170f0f08170c0e090b0d0c,
    0x012f17091717091f1717080c17170f0f080c0a090d0b]) (n := 45)
  decide +kernel

/-- 86 leaves below this path. -/
theorem tile0418 : Checked
    (route [12, 1, 2, 7, 11, 13, 8, 7, 8, 9, 0, 0, 4, 2]) := by
  apply checked (s := stream [
    0x09170c0b2f0d0d0f0f0f0c0f0f0f0f0c0c0d080d17170f170c0908170d0f0d0f0d0f0a0d0a1f0c0b,
    0x0d0f1f090f1708171f170b0d0908170f0f0c170f0a0f0b080e17171708170b0e170c090c0f170d1f,
    0x090f170f0f080f0f0a080e0d0f0f0f09170c0e17170b0f0a0a0f0d0d170c0b0c0f170f0f0f090c08,
    0x080f0f1709080f170f0f0c080b171709090c170f17090c0f0d0f0a0a2f0f0d0f0a0d0d0b0f0f0a0f,
    0x011f17090f0f0f0f0f0c090c]) (n := 45)
  decide +kernel

/-- 55 leaves below this path. -/
theorem tile0435 : Checked
    (route [3, 6, 1, 9, 2, 3, 8, 10, 1, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x080f0d0a0f1f0f0d0a0b0f0f0f0c0f0b0a090c0f170a170b170c0f0c0c0817170c0f0c0d0f0f0c0c,
    0x09170b0f0d0a090c171f17090e170c1f0b0f0c0c170f0f0f0908170d170f0b090a0f0f0a0f0f0f09,
    0x010f170f0a0d0f170a0f0b0f0e090f17170b080f170a170b0f0a0d170f0f]) (n := 45)
  decide +kernel

/-- 9 leaves below this path. -/
theorem tile0515 : Checked
    (route [5, 4, 3, 9, 11, 6, 0, 8, 10, 1, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x0127270d1f0c170f0a17081f0c270f0c090d]) (n := 45)
  decide +kernel

/-- 33 leaves below this path. -/
theorem tile0550 : Checked
    (route [1, 10, 4, 9, 6, 0, 8, 9, 8, 7, 0, 4, 2]) := by
  apply checked (s := stream [
    0x081f0a081f0c0b1f1f0f170a08170c0b0947372f0908270c0b2f0c170c17270d170c0f0f0c0c0d0e,
    0x01170f080f0c0f0f0809270b170c170d0f0c17170c170f0d0f17]) (n := 45)
  decide +kernel

/-- 53 leaves below this path. -/
theorem tile0667 : Checked
    (route [10, 1, 10, 1, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c0c0f0d0f0f0c0c0a0e0b0a0f170c0f170c0a17270a0f0f0c0c0f170c0f0c0f170c170c0a0a0b09,
    0x0f0d0c17170c090f0f0c0c0a0b0e1f17170c170f0c0c0e17170a17170f0c0c170d0f0f0c0c171717,
    0x0117170a17170c0f0f0c0c17170f0d0c170f0d090f0f0c0c171f]) (n := 45)
  decide +kernel

/-- 66 leaves below this path. -/
theorem tile0710 : Checked
    (route [8, 6, 10, 1, 2, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0f0c1f171f090f0f0c0c0e0d0c0f170f0c170f0c0f0f0c0c0e0e0c17170c0f0f0f0f0c0c0e0c0a08,
    0x0f0f0f0c0c0e0c0f0f080a0a0f1f0d0f1708170f0e17170e08091f171f0b090c1717170c090a0d17,
    0x17170e0c0f0f080a090d0f17170f0f080e090d1727090c0c0f0f0f0c0f0c0f0f0c0c0e0c0f0f080f,
    0x011f170f0f0808170f0f0808]) (n := 45)
  decide +kernel

/-- 56 leaves below this path. -/
theorem tile0722 : Checked
    (route [7, 8, 2, 4, 11, 6, 1, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0b0f0f080f0f090f0e0e0f170f0e0e0c0b08170f0f0c0e17170c0c170f170c0e17170c0c080a090d,
    0x170a17170c0c08171f170c0e1f1f0c0f0f090e0e1717170c1f0e0e0c1f0f091717170c0e1f0f090c,
    0x011f170f0c0f0f0c170e170f0e0c0e0d0f0f0f0c0e0f0a170f0c0c170f0f0c0e]) (n := 45)
  decide +kernel

/-- 81 leaves below this path. -/
theorem tile0773 : Checked
    (route [13, 0, 8, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x0c0e170c0a090e0f0f0f08090c0d0817170f0f0c171717080f0a091f0c0e0d0e170c0a09170f0d0c,
    0x0d0c0f0f0c1f171f0c0f0f080c0e17170f0b17090e170b0f17170f090f0b1f0c0e0d0c0f1f0f0f08,
    0x0f17171f09170c0e0d0c0f17170c0e170c0a090d0f0f0f0f08090d0c0e0f0f0d0f170d0f0c0d170f,
    0x17171717170c090e0d170a0e170c170f0d170c0f170f0c0d170f0f0c170c0e1717170f090c0e0f0b,
    0x0117]) (n := 45)
  decide +kernel

/-- 20 leaves below this path. -/
theorem tile0775 : Checked
    (route [4, 9, 1, 6, 7, 8, 9, 0, 8, 7, 4, 2]) := by
  apply checked (s := stream [
    0x010f1708170f0c0f0c0f170f0c0d170c080f0c0f0f1f08091717170c090c0f0f080f0f080c0c0e0e]) (n := 45)
  decide +kernel

/-- 20 leaves below this path. -/
theorem tile0870 : Checked
    (route [1, 9, 5, 4, 0, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x01170f1f0c0f1f0c0a170f0f0d0c090b171727170a0d0c1f091f17170c0f0d0d17092f270d0c0a0b]) (n := 45)
  decide +kernel

/-- 31 leaves below this path. -/
theorem tile0875 : Checked
    (route [10, 1, 2, 4, 7, 8, 0, 0, 8, 9, 6, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x0c0b27170d0c1f170d1f0c0a0f1f0c1f17170d0a17170c170d0c0b0f0f0c170d170f0d0c0a090b0d,
    0x011f1717090c0f170c0f170a090f170f09170f0f0d0d]) (n := 45)
  decide +kernel

/-- 8 leaves below this path. -/
theorem tile0958 : Checked
    (route [2, 4, 8, 7, 8, 13, 0, 4, 11, 2]) := by
  apply checked (s := stream [
    0x011717170c170f0f0c0d170a0809170a]) (n := 45)
  decide +kernel

/-- 32 leaves below this path. -/
theorem tile1046 : Checked
    (route [3, 6, 5, 0, 13, 2, 3, 8, 11, 12, 6, 2, 4, 7, 8, 2, 0, 0, 8, 9]) := by
  apply checked (s := stream [
    0x170d091f17091709170c170d0b0d1f17091709170c0b0f1f0f090a170b1709170c170f0c0b090f0c,
    0x011f2f1709170c0a171717080a170c170d0f1f17090a170c]) (n := 45)
  decide +kernel

/-- 51 leaves below this path. -/
theorem tile1144 : Checked
    (route [4, 6, 10, 3, 12, 1, 11, 6, 2, 0, 4, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x2f0b0f0f080f0b1f0c0e0a17170c170b2727170e081f0c2f170c0b0a09370c1f17091f17090a0d0d,
    0x0f171708170b0d170c0a27170c1f0b090d1f0c0827170c17170c0b17170c170b091f1f1f08081f0c,
    0x010f0f0f0c0f0f17170c080d091f0c0d17170f0c170b]) (n := 45)
  decide +kernel

/-- 18 leaves below this path. -/
theorem tile1235 : Checked
    (route [11, 2, 8, 11, 0, 4, 11, 8, 2, 7, 0, 8, 9]) := by
  apply checked (s := stream [
    0x01170f081f170917270a1f09172f0a1f09080a0d17270a1f091717370b0a0f1f0a09080e]) (n := 45)
  decide +kernel

/-- 30 leaves below this path. -/
theorem tile1269 : Checked
    (route [9, 8, 11, 6, 0, 2, 8, 0, 1, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0f0c0c1f0f0f0b0c0d0f0f0b0f0f0b0c1f0f0c0c0d08171717170d0c170b0a271f1709170b0d0c0b,
    0x0117270c1f0f0f0b0c0d171f0c17170c0d090f17]) (n := 45)
  decide +kernel

/-- 17 leaves below this path. -/
theorem tile1307 : Checked
    (route [13, 2, 1, 7, 0, 8, 2, 4, 7, 8, 9]) := by
  apply checked (s := stream [
    0x0117170d0f0c1f171f1f0f0a080e0f0f08170c171f170c0e08090f0f080c0e0d0f0c]) (n := 45)
  decide +kernel

end SPR.N8.Atlas566
