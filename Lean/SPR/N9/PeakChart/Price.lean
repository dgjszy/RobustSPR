import SPR.N9.PeakChart.Defect
import SPR.N9.PeakChart.Early
import SPR.N9.PeakChart.Center

/-!
# A common high-root constraint for the four transformed prices

The shifts are expressed in the image coordinates. No choice of the
peak index is required, including when several rows have the same price.
-/

noncomputable section
namespace SPR.N9.PeakChart
open Pencil Pencil.Middle Split Chord9.Free FifthGain

variable {M : Face} (q : Secant.Peak M)

local notation "J" => image q

def A := J (r M) + J (s M) - J (c M)
def B := J (R M) + J (P M) - J (η M)

theorem rows :
    J (Y M) * (J (Y M) - J (l M)) * (J (Y M) - J (I M)) <
      (J (Y M) - J (h M)) * (J (Y M) - A q) * (J (Y M) - B q) := by
  have hy : h M < Y M := (Descent.fifthRow M).weak
  have hs : s M < Y M := (Descent.fifthRow M).low 3 (by decide) (by decide)
  have hp : P M < Y M := (Pz M).trans ((zI M).trans (Descent.fifthRow M).hi)
  exact reduced (strict q (rc M) (((RiseData.cs M).trans hs).trans (yt q)))
    (strict q (RiseData.cs M) (hs.trans (yt q))) (strict q hs (yt q))
    (strict q (Rη M) ((((ηe M).trans (eP M)).trans hp).trans (yt q)))
    (strict q ((ηe M).trans (eP M)) (hp.trans (yt q))) (strict q hp (yt q))
    (strict q hy (yt q)) (comparison q)

theorem price :
    J (h M) + A q + B q +
      (J (h M) - J (l M)) * (J (h M) - J (I M)) / (J (Y M) - J (h M)) <
        J (l M) + J (I M) + A q * B q / J (Y M) :=
  defect (div_pos (Descent.fifthRow M).tp (pos q (yt q)))
    (strict q (Descent.fifthRow M).weak (yt q)) (rows q)

theorem large (ha : A q * B q ≤ (J (h M) - J (l M)) * (J (h M) - J (I M))) :
    J (h M) + A q + B q < J (l M) + J (I M) :=
  large_gap (div_pos (Descent.fifthRow M).tp (pos q (yt q)))
    (div_pos (M.wp 5 (by decide) (by decide)) (pos q (ht q)))
    (strict q (Descent.fifthRow M).weak (yt q))
    (strict q (lh M) (ht q)) (strict q (Secant.hw M) (ht q)) (rows q) ha

end SPR.N9.PeakChart
end
