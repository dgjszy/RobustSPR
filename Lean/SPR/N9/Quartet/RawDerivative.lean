import SPR.N9.Quartet.Boost

/-!
# Transport the actual two corrected derivatives
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Shape

variable {L : Frame} [L.Active] {I : Plot L} {P : Bridge I} {K : Remainder P} (F : Shape K)


open Plot

include F in
theorem compared {j : ℝ} (h₀ : 0 ≤ j) (hj : j ≤ K.amount) (hf : funded I j) :
    (1 + I.cost) * net I j < L.c₀ * I.r ^ 2 * (I.cost / (1 + I.cost)) -
      L.d₀ / L.m * I.r ^ 2 + 2 * L.c₀ * I.r * I.price := by
  have hd := F.cap hj hf
  obtain ⟨hn,hk⟩ := net_bounds h₀ hf hd
  have hc := cp hd
  obtain ⟨hA,_,a,b,ha,hb,ha₀,he,hb₀⟩ := I.front_move
  obtain ⟨hm,hg⟩ := I.in_contact ha
  obtain ⟨hp,_⟩ := F.out_contact hb
  have hr := factor_cover L.mpos L.pp hc I.rp I.payoff (zlim L) hn hk
  -- The outgoing rate has to be positive *before* we increase the incoming gain.
  have hb' := (mul_nonneg (sq_nonneg _) ha₀).trans hb₀
  have hnet := (add_nonneg (mul_nonneg I.front_move.up.1.le hn) hb').trans_lt
    (F.out_net hj hb)
  have hpos := mul_pos I.pot_p hnet
  rw [←mul_assoc,←hp] at hpos
  have hrate := pos_of_mul_pos_right hpos (L.f_pos (L.hm.trans L.mp)).le
  have hu := I.transfer hpos.le (F.derivatives hd) (F.boost_paid hd hrate)
  rw [hm,hp] at hu
  rw [← I.recover]
  exact carry_derivative I.pot_m I.movement hA hc I.cost_pos hn ha₀
    (compensated hn ha₀ he hb₀ hr) hu hg (F.out_net hj hb)

end Shape

end
end SPR.N9.Quartet
