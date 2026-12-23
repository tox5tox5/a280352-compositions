import OscAnalysis
import OscCheck0
import OscCheck1
import OscCheck2
import OscCheck3
import OscCheck4
import OscCheck5
import OscCheck6
import OscCheck7
import OscCheck8
import OscCheck9
import OscCheck10
import OscCheck11
import OscCheck12
import OscCheck13
import OscCheck14
import OscCheck15

/-! # Borysowicz's second conjecture on OEIS A280352 -/

namespace Osc
open Real Finset Filter Topology

theorem good_small {N : ℕ} (h1 : 781 ≤ N) (h2 : N < 45181) : Good N := by
  obtain ⟨i, j, hi, hj, rfl⟩ : ∃ i j, i < 111 ∧ j < 400 ∧ N = 781 + 400*i + j :=
    ⟨(N-781)/400, (N-781)%400, by omega, by omega, by omega⟩
  clear h1 h2
  interval_cases i
  · exact start_good (by norm_num) c0 j hj
  · exact start_good (by norm_num) c1 j hj
  · exact start_good (by norm_num) c2 j hj
  · exact start_good (by norm_num) c3 j hj
  · exact start_good (by norm_num) c4 j hj
  · exact start_good (by norm_num) c5 j hj
  · exact start_good (by norm_num) c6 j hj
  · exact start_good (by norm_num) c7 j hj
  · exact start_good (by norm_num) c8 j hj
  · exact start_good (by norm_num) c9 j hj
  · exact start_good (by norm_num) c10 j hj
  · exact start_good (by norm_num) c11 j hj
  · exact start_good (by norm_num) c12 j hj
  · exact start_good (by norm_num) c13 j hj
  · exact start_good (by norm_num) c14 j hj
  · exact start_good (by norm_num) c15 j hj
  · exact start_good (by norm_num) c16 j hj
  · exact start_good (by norm_num) c17 j hj
  · exact start_good (by norm_num) c18 j hj
  · exact start_good (by norm_num) c19 j hj
  · exact start_good (by norm_num) c20 j hj
  · exact start_good (by norm_num) c21 j hj
  · exact start_good (by norm_num) c22 j hj
  · exact start_good (by norm_num) c23 j hj
  · exact start_good (by norm_num) c24 j hj
  · exact start_good (by norm_num) c25 j hj
  · exact start_good (by norm_num) c26 j hj
  · exact start_good (by norm_num) c27 j hj
  · exact start_good (by norm_num) c28 j hj
  · exact start_good (by norm_num) c29 j hj
  · exact start_good (by norm_num) c30 j hj
  · exact start_good (by norm_num) c31 j hj
  · exact start_good (by norm_num) c32 j hj
  · exact start_good (by norm_num) c33 j hj
  · exact start_good (by norm_num) c34 j hj
  · exact start_good (by norm_num) c35 j hj
  · exact start_good (by norm_num) c36 j hj
  · exact start_good (by norm_num) c37 j hj
  · exact start_good (by norm_num) c38 j hj
  · exact start_good (by norm_num) c39 j hj
  · exact start_good (by norm_num) c40 j hj
  · exact start_good (by norm_num) c41 j hj
  · exact start_good (by norm_num) c42 j hj
  · exact start_good (by norm_num) c43 j hj
  · exact start_good (by norm_num) c44 j hj
  · exact start_good (by norm_num) c45 j hj
  · exact start_good (by norm_num) c46 j hj
  · exact start_good (by norm_num) c47 j hj
  · exact start_good (by norm_num) c48 j hj
  · exact start_good (by norm_num) c49 j hj
  · exact start_good (by norm_num) c50 j hj
  · exact start_good (by norm_num) c51 j hj
  · exact start_good (by norm_num) c52 j hj
  · exact start_good (by norm_num) c53 j hj
  · exact start_good (by norm_num) c54 j hj
  · exact start_good (by norm_num) c55 j hj
  · exact start_good (by norm_num) c56 j hj
  · exact start_good (by norm_num) c57 j hj
  · exact start_good (by norm_num) c58 j hj
  · exact start_good (by norm_num) c59 j hj
  · exact start_good (by norm_num) c60 j hj
  · exact start_good (by norm_num) c61 j hj
  · exact start_good (by norm_num) c62 j hj
  · exact start_good (by norm_num) c63 j hj
  · exact start_good (by norm_num) c64 j hj
  · exact start_good (by norm_num) c65 j hj
  · exact start_good (by norm_num) c66 j hj
  · exact start_good (by norm_num) c67 j hj
  · exact start_good (by norm_num) c68 j hj
  · exact start_good (by norm_num) c69 j hj
  · exact start_good (by norm_num) c70 j hj
  · exact start_good (by norm_num) c71 j hj
  · exact start_good (by norm_num) c72 j hj
  · exact start_good (by norm_num) c73 j hj
  · exact start_good (by norm_num) c74 j hj
  · exact start_good (by norm_num) c75 j hj
  · exact start_good (by norm_num) c76 j hj
  · exact start_good (by norm_num) c77 j hj
  · exact start_good (by norm_num) c78 j hj
  · exact start_good (by norm_num) c79 j hj
  · exact start_good (by norm_num) c80 j hj
  · exact start_good (by norm_num) c81 j hj
  · exact start_good (by norm_num) c82 j hj
  · exact start_good (by norm_num) c83 j hj
  · exact start_good (by norm_num) c84 j hj
  · exact start_good (by norm_num) c85 j hj
  · exact start_good (by norm_num) c86 j hj
  · exact start_good (by norm_num) c87 j hj
  · exact start_good (by norm_num) c88 j hj
  · exact start_good (by norm_num) c89 j hj
  · exact start_good (by norm_num) c90 j hj
  · exact start_good (by norm_num) c91 j hj
  · exact start_good (by norm_num) c92 j hj
  · exact start_good (by norm_num) c93 j hj
  · exact start_good (by norm_num) c94 j hj
  · exact start_good (by norm_num) c95 j hj
  · exact start_good (by norm_num) c96 j hj
  · exact start_good (by norm_num) c97 j hj
  · exact start_good (by norm_num) c98 j hj
  · exact start_good (by norm_num) c99 j hj
  · exact start_good (by norm_num) c100 j hj
  · exact start_good (by norm_num) c101 j hj
  · exact start_good (by norm_num) c102 j hj
  · exact start_good (by norm_num) c103 j hj
  · exact start_good (by norm_num) c104 j hj
  · exact start_good (by norm_num) c105 j hj
  · exact start_good (by norm_num) c106 j hj
  · exact start_good (by norm_num) c107 j hj
  · exact start_good (by norm_num) c108 j hj
  · exact start_good (by norm_num) c109 j hj
  · exact start_good (by norm_num) c110 j hj

/-- First half of the conjecture: `|b(n) - 1| < 0.015` for every `n > 781`. -/
theorem conjecture_bound {n : ℕ} (hn : 781 < n) : |b n - 1| < 0.015 := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N+1 := ⟨n-1, by omega⟩
  rcases lt_or_ge N 45181 with h | h
  · exact good_bound (by omega) (good_small (by omega) h)
  · have h1 := abs_le.1 (main_est (by omega : 45000 ≤ N))
    have hq := q_le
    have hq0 := exp_pos (-(π^2/2))
    set q := exp (-(π^2/2))
    set t := cos (2*π*√((N:ℝ)+9/4))
    have ht : |q*t| ≤ 0.0072 := by
      rw [abs_mul, abs_of_pos hq0]
      calc q*|t| ≤ 0.0072*1 := by gcongr; exact abs_cos_le_one _
        _ = _ := by norm_num
    have h2 := abs_le.1 ht
    rw [abs_lt]
    norm_num at h1 h2 ⊢
    constructor <;> linarith

theorem q_ge : 0.005 ≤ exp (-(π^2/2)) := by
  have h1 : exp (-5) ≤ exp (-(π^2/2)) := exp_le_exp.2 (by nlinarith [pi_lt_d4, pi_pos])
  have h2 : exp (-5:ℝ) = (exp 1 ^ 5)⁻¹ := by rw [← exp_nat_mul, ← exp_neg]; norm_num
  have h3 : exp 1 ^ 5 ≤ 200 := by
    calc exp 1 ^ 5 ≤ 2.72^5 := by gcongr; linarith [exp_one_lt_d9]
      _ ≤ _ := by norm_num
  rw [h2] at h1
  refine le_trans ?_ h1
  calc (0.005:ℝ) = (200:ℝ)⁻¹ := by norm_num
    _ ≤ _ := by gcongr

theorem cos_small {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 0.01) : 0.9 ≤ cos (2*π*x) := by
  have h := one_sub_sq_div_two_le_cos (x := 2*π*x)
  have h2 : 2*π*x ≤ 0.1 := by nlinarith [pi_lt_d4, pi_pos]
  have h3 : 0 ≤ 2*π*x := by positivity
  nlinarith

/-- Along `n = m²` the sequence stays below `0.993`. -/
theorem low {m : ℕ} (hm : 300 ≤ m) : b (m^2) ≤ 0.993 := by
  obtain ⟨N, hN⟩ : ∃ N, m^2 = N+1 := ⟨m^2-1, (Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))).symm⟩
  have hN2 : 45000 ≤ N := by nlinarith
  have hmr : (300:ℝ) ≤ m := by exact_mod_cast hm
  have hNm : (N:ℝ)+9/4 = m^2+5/4 := by
    have : ((m^2:ℕ):ℝ) = N+1 := by exact_mod_cast hN
    push_cast at this; linarith
  have h := (abs_le.1 (main_est hN2)).2
  rw [hNm] at h
  set r := √((m:ℝ)^2+5/4)
  have hr2 : r^2 = m^2+5/4 := sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have r1 : (m:ℝ) ≤ r := by nlinarith
  have r2 : r - m ≤ 0.01 := by nlinarith
  have hc := cos_small (sub_nonneg.2 r1) r2
  have e : cos (2*π*(r-m)) = cos (2*π*r) := by
    rw [show 2*π*(r-m) = 2*π*r - m*(2*π) by ring, cos_sub_nat_mul_two_pi]
  rw [e] at hc
  have := mul_le_mul q_ge hc (by norm_num) (exp_pos _).le
  rw [hN]
  norm_num at h this ⊢
  linarith

/-- Along `n = m² + m` it stays above `1.007`. -/
theorem high {m : ℕ} (hm : 300 ≤ m) : 1.007 ≤ b (m^2+m) := by
  obtain ⟨N, hN⟩ : ∃ N, m^2+m = N+1 := ⟨m^2+m-1, by omega⟩
  have hN2 : 45000 ≤ N := by nlinarith
  have hmr : (300:ℝ) ≤ m := by exact_mod_cast hm
  have hNm : (N:ℝ)+9/4 = (m+1/2)^2+1 := by
    have : ((m^2+m:ℕ):ℝ) = N+1 := by exact_mod_cast hN
    push_cast at this; linarith
  have h := (abs_le.1 (main_est hN2)).1
  rw [hNm] at h
  set r := √(((m:ℝ)+1/2)^2+1)
  have hr2 : r^2 = (m+1/2)^2+1 := sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have r1 : (m:ℝ)+1/2 ≤ r := by nlinarith
  have r2 : r - (m+1/2) ≤ 0.01 := by nlinarith
  have hc := cos_small (sub_nonneg.2 r1) r2
  have e : cos (2*π*(r-(m+1/2))) = - cos (2*π*r) := by
    rw [show 2*π*(r-(m+1/2)) = (2*π*r - m*(2*π)) - π by ring, cos_sub_pi, cos_sub_nat_mul_two_pi]
  rw [e] at hc
  have := mul_le_mul q_ge hc (by norm_num) (exp_pos _).le
  rw [hN]
  norm_num at h this ⊢
  linarith

/-- Second half of the conjecture: `b(n)` has no limit. -/
theorem conjecture_no_limit : ¬ ∃ L : ℝ, Tendsto b atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have t1 : Tendsto (fun m : ℕ => m^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have t2 : Tendsto (fun m : ℕ => m^2+m) atTop atTop := tendsto_atTop_mono (fun m => Nat.le_add_right _ _) t1
  have h1 : L ≤ 0.993 := le_of_tendsto (hL.comp t1) (eventually_atTop.2 ⟨300, fun m hm => low hm⟩)
  have h2 : 1.007 ≤ L := ge_of_tendsto (hL.comp t2) (eventually_atTop.2 ⟨300, fun m hm => high hm⟩)
  norm_num at h1 h2
  linarith

#print axioms conjecture_bound
#print axioms conjecture_no_limit
end Osc
