import SPR.N9.Pencil.Frame
import SPR.N9.Split.Close

/-!
# The last four physical rows fix the complete ordered reciprocal frame
-/

namespace SPR.N9.Pencil

noncomputable section

open Split Bands Polynomial

abbrev Face := Limit.Model Limit.last

/-- The final five positions of a positive model, with no restriction on earlier cuts. -/
class Trail (d : Pattern) : Prop where
  positive : d.chart = .positive
  same : ∀ i : Fin 10, 5 ≤ i → d.cell i = Limit.last.cell i

instance : Trail Limit.last := ⟨rfl,fun _ _ => rfl⟩

variable {ptn : Pattern} [Trail ptn]
variable (M : Limit.Model ptn)

abbrev E := source M false
abbrev H := source M true
abbrev k := (H M).k

theorem tp (i : Fin 10) (hi : 0 < i) : 0 < M.t i :=
  M.init.trans_lt (M.strict hi)

def frame : Frame where
  S := (H M).scale.flip
  good := (H M).valid.reflect
  fixed := zero_constant M
  a := k M / M.t 9
  b := k M / M.t 8
  u := k M / M.t 7
  v := k M / M.t 6
  r := k M / M.D.w 8
  c := k M / M.D.w 7
  s := k M / M.D.w 6
  η := k M / (E M).n
  ξ := k M / (E M).δ
  aa := div_lt_div_of_pos_left (H M).kp (tp M 9 (by decide))
    (show M.t 9 < (H M).n from by
      have hz := M.before 9 (tp M 9 (by decide)) true 3 (by
        unfold Pattern.source
        rw [Trail.positive,Trail.same _ (by decide)]; decide)
      rw [Trail.same _ (by decide)] at hz
      exact hz)
  ar := div_lt_div_of_pos_left (H M).kp (M.wp 8 (by decide) (by decide))
    (M.left 9 8 (by decide) (by rw [Trail.same _ (by decide)]; decide))
  rb := div_lt_div_of_pos_left (H M).kp (tp M 8 (by decide))
    (M.right 8 8 (by rw [Trail.same _ (by decide)]; decide) (by decide))
  br := div_lt_div_of_pos_left (H M).kp (H M).dp
    (show (H M).δ < M.t 8 from by
      have hz := M.after 8 (tp M 8 (by decide)) true 3 (by
        unfold Pattern.source
        rw [Trail.positive,Trail.same _ (by decide)]; decide)
      rw [Trail.same _ (by decide)] at hz
      exact hz)
  re := div_lt_div_of_pos_left (H M).kp (E M).np
    (M.bands false false true true 3 3 (by decide))
  ex := div_lt_div_of_pos_left (H M).kp (E M).dp (E M).dn
  xp := div_lt_div_of_pos_left (H M).kp (H M).gp
    (M.bands true true false true 2 3 (by decide))
  pu := div_lt_div_of_pos_left (H M).kp (tp M 7 (by decide))
    (show M.t 7 < (H M).γ from by
      have hz := M.before 7 (tp M 7 (by decide)) true 2 (by
        unfold Pattern.source
        rw [Trail.positive,Trail.same _ (by decide)]; decide)
      rw [Trail.same _ (by decide)] at hz
      exact hz)
  us := div_lt_div_of_pos_left (H M).kp (M.wp 6 (by decide) (by decide))
    (M.left 7 6 (by decide) (by rw [Trail.same _ (by decide)]; decide))
  sv := div_lt_div_of_pos_left (H M).kp (tp M 6 (by decide))
    (M.right 6 6 (by rw [Trail.same _ (by decide)]; decide) (by decide))
  last := (div_lt_one (tp M 6 (by decide))).mpr
    (by
      have hz := M.after 6 (tp M 6 (by decide)) true 2 (by
        unfold Pattern.source
        rw [Trail.positive,Trail.same _ (by decide)]; decide)
      rw [Trail.same _ (by decide)] at hz
      exact hz)
  bc := div_lt_div_of_pos_left (H M).kp (M.wp 7 (by decide) (by decide))
    (M.left 8 7 (by decide) (by rw [Trail.same _ (by decide)]; decide))
  cu := div_lt_div_of_pos_left (H M).kp (tp M 7 (by decide))
    (M.right 7 7 (by rw [Trail.same _ (by decide)]; decide) (by decide))

theorem cut {t : ℝ} (ht : t < (E M).i) : t / k M ≤ (frame M).S.y := by
  have he : (frame M).S.y = (H M).π / k M := (tracks M).sy
  rw [he]
  exact (div_lt_div_of_pos_right (ht.trans (tracks M).rise) (H M).kp).le

def move (t : ℝ) (h : 0 ≤ t) (ht : t < (E M).i) : Move :=
  ⟨frame M,t/k M,div_nonneg h (H M).kp.le,cut M ht⟩
end
end SPR.N9.Pencil

