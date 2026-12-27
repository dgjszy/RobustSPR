import SPR.N9.NearTable.Tree

/-!
# Checked projective comparisons for both signs, including distances below 13/20

The split symbols name the axis that is halved. A leaf marked other
proves the excluded charge condition on that entire subinterval.
-/

noncomputable section
namespace SPR.N9.NearTable

open Tree

def W := cut .width
def U := cut .ratio
def G := cut .gap

def topTree :=
  U main (G
    (U main (G main (W main (U main (G main (U (W main (G main (U main other))) other))))))
    (U main (U main (G (G (U (G (U main other) other) other) other) other))))

def shortTree := U main (U main main)
def middleTree := G (U other main) (G (U other main) main)
def upperTree :=
  W (W main (G (U other (U other main)) (U other (U (G (W main other) main) main))))
    (G other (U other (U other (W
      (G (U other main) (U (W (G (U other main) main) (G other (U other main))) main))
      (G other (U other (W main other)))))))

def narrow : PeakCone.Range := ⟨65,101,100⟩
def wide : PeakCone.Range := ⟨24,45,20⟩

set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

theorem cap_ray : (box ray unit).check .cap := by decide +kernel
theorem low_tiny : (box tiny unit).check .low := by decide +kernel
theorem top_tiny : (box tiny unit).check .top := by decide +kernel
theorem low_core : (box core unit).check .low := by decide +kernel
theorem cut_core : (box core unit).check .cut := by decide +kernel
theorem top_narrow : topTree.check .top .excess (box narrow unit) := by decide +kernel

theorem first_tiny : (box tiny unit).check .first := by decide +kernel
theorem second_tiny : (box tiny unit).check .second := by decide +kernel
theorem first_short : shortTree.check .first .first (box short eighth) := by decide +kernel
theorem second_short : (box short eighth).check .second := by decide +kernel
theorem first_middle : middleTree.check .first .cap (box middle fourth) := by decide +kernel
theorem second_middle : (box middle fourth).check .second := by decide +kernel
theorem first_upper : upperTree.check .first .cap (box wide third) := by decide +kernel
theorem second_upper : (box wide third).check .second := by decide +kernel

end SPR.N9.NearTable
end
