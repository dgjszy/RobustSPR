import SPR.N9.PeakJet.Early

/-!
# Closing the peak from the actual masses, derivatives and three readings
-/
namespace SPR.N9.PeakJet
noncomputable section

open PeakCone SPR.N8.TailPeak

namespace Model
variable (M : Model)

def oddRate (i : Fin 4) := M.G-n i-M.δ
def oddFee (i : Fin 4) := n i*(M.G-(n i+1)/2)+M.δ*(M.G-n i)
def evenFee (i : Fin 5) := M.bend i + M.l*M.pace i

theorem impossible {r : Fin 5 → ℝ} {s : Fin 4 → ℝ} {b d : ℝ}
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i)
    (hv : ∑ i, r i < 1 - ∑ i, s i)
    (h1 : M.rate+M.l*(1-∑ i, s i)+∑ i, r i*M.pace i = ∑ i, s i*M.oddRate i)
    (h2 : M.curve+∑ i, s i*M.oddFee i ≤ ∑ i, r i*M.evenFee i)
    (hp : (∑ i, r i*q M.Z 1^i.val)*M.sheets M.Z ≤ M.cap M.Z)
    (hq : ∀ x : ℝ, 0 < x → x*M.l = 2 → ∑ i, s i*odd M.G M.δ x i ≤ M.val x)
    (hj : b*M.sheets M.G ≤ M.cap M.G) (hd : 0 ≤ d) (he : r 0 ≤ b*d)
    (hf : d*(q M.G M.a*q M.G M.B*q M.G (-M.l)*q M.G 1) ≤ M.small*(1+M.l)) :
    False := by
  let P := M.peak r s hr hs
  have h : P.AtPeak := ⟨hv,h1,h2,M.at_left hp⟩
  have hu := reflected P h (f := M.path) M.main.1 (fun x hx hxl =>
    (hq x hx hxl).trans (M.path_eq hx).symm.le)
  exact P.impossible h hu (M.first_bound hj hd he hf)

end Model
end
end SPR.N9.PeakJet
