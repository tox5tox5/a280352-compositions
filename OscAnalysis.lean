import OscCore
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # OEIS A280352: local limit theorem, Poisson summation, and the estimate for large n -/

namespace Osc
open Real
/-- Upper Stirling bound with the error `1/(12 n)`. -/
theorem log_factorial_le {n : ℕ} (hn : n ≠ 0) :
    log (n.factorial : ℝ) ≤ n * log n - n + log n / 2 + log (2 * π) / 2 + 1 / (12 * n) := by
  have key : ∀ m : ℕ, log (Stirling.stirlingSeq n) - log (Stirling.stirlingSeq (n + m)) ≤
      1 / (12 * n) - 1 / (12 * ((n + m : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h := Stirling.log_stirlingSeq_sdiff_le (n + m)
      have hp : (0:ℝ) < ((n + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + m)
      have e : 1 / (12 * ((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + 1)) =
          1 / (12 * ((n + m : ℕ) : ℝ)) - 1 / (12 * ((n + (m + 1) : ℕ) : ℝ)) := by
        push_cast at hp ⊢
        have : (0:ℝ) < n + (m + 1) := by linarith
        field_simp
        ring
      rw [e] at h
      have : n + m + 1 = n + (m + 1) := by ring
      rw [this] at h
      linarith
  have hlim : Filter.Tendsto (fun m : ℕ => log (Stirling.stirlingSeq (n + m))) Filter.atTop (nhds (log √π)) := by
    have h := Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)
    have h2 := h.comp (Filter.tendsto_add_atTop_nat n)
    refine h2.congr fun m => ?_
    simp [add_comm]
  have h1 : log (Stirling.stirlingSeq n) - log √π ≤ 1 / (12 * n) := by
    refine le_of_tendsto (hlim.const_sub _) (Filter.Eventually.of_forall fun m => ?_)
    have : (0:ℝ) ≤ 1 / (12 * ((n + m : ℕ) : ℝ)) := by positivity
    linarith [key m]
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [Stirling.log_stirlingSeq_formula, log_sqrt pi_pos.le, log_div hn'.ne' (exp_pos _).ne', log_exp,
    log_mul (by norm_num) hn'.ne'] at h1
  rw [log_mul (by norm_num) pi_pos.ne']
  linarith
theorem cexp_split (A B : ℝ) : Complex.exp ((A:ℂ) + (B:ℂ) * Complex.I) = ((exp A : ℝ) : ℂ) * (((cos B : ℝ) : ℂ) + ((sin B : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_add, Complex.exp_mul_I]; push_cast; rfl
theorem cexp_re (A B : ℝ) : (Complex.exp ((A:ℂ) + (B:ℂ) * Complex.I)).re = exp A * cos B := by
  rw [cexp_split, Complex.re_ofReal_mul]; simp [Complex.cos_ofReal_re]
theorem cexp_norm (A B : ℝ) : ‖Complex.exp ((A:ℂ) + (B:ℂ) * Complex.I)‖ = exp A := by
  rw [Complex.norm_exp]; simp
theorem summable_gauss {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    Summable fun m : ℤ => Complex.exp (-(a:ℂ) * (m:ℂ) ^ 2 + (θ * m : ℝ) * Complex.I) := by
  have h : Summable fun m : ℤ => exp (-a * (m:ℝ) ^ 2) := by
    have := (summable_pow_mul_jacobiTheta₂_term_bound 0 (T := a/π) (by positivity) 0)
    refine this.congr fun m => ?_
    have : π ≠ 0 := pi_ne_zero
    simp
    field_simp
  refine Summable.of_norm (h.congr fun m => ?_)
  have : (-(a:ℂ) * (m:ℂ) ^ 2) = ((-a * (m:ℝ)^2 : ℝ) : ℂ) := by push_cast; ring
  rw [this, cexp_norm]

/-- Poisson summation for a shifted and tilted Gaussian, in real form. -/
theorem poisson {β : ℝ} (hβ : 0 < β) (α s : ℝ) :
    ∑' k : ℤ, exp (-β * ((k:ℝ) + α) ^ 2 + s * ((k:ℝ) + α)) =
      √(π / β) * exp (s ^ 2 / (4 * β)) *
        ∑' m : ℤ, exp (-(π ^ 2 / β) * (m:ℝ) ^ 2) * cos (2 * π * (α - s / (2 * β)) * m) := by
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hβ' : (β:ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have h := Complex.tsum_exp_neg_quadratic (a := ((β / π : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity)
    (((s - 2 * β * α) / (2 * π) : ℝ) : ℂ)
  have hs : (1 / ((β / π : ℝ) : ℂ) ^ (1/2 : ℂ)) = ((√(π/β) : ℝ) : ℂ) := by
    have : ((1/2 : ℂ)) = ((1/2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, ← Complex.ofReal_cpow (by positivity), ← sqrt_eq_rpow, ← Complex.ofReal_one,
      ← Complex.ofReal_div, one_div, ← sqrt_inv, inv_div]
  rw [hs] at h
  have hL : ((∑' k : ℤ, exp (-β * ((k:ℝ) + α) ^ 2 + s * ((k:ℝ) + α)) : ℝ) : ℂ) =
      ((exp (-β * α^2 + s * α) : ℝ) : ℂ) * ∑' n : ℤ, Complex.exp (-π * ((β / π : ℝ) : ℂ) * n ^ 2 +
        2 * π * (((s - 2 * β * α) / (2 * π) : ℝ) : ℂ) * n) := by
    rw [Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hR : ∀ m : ℤ, Complex.exp (-π / ((β / π : ℝ) : ℂ) * (m + Complex.I * (((s - 2 * β * α) / (2 * π) : ℝ) : ℂ)) ^ 2) =
      ((exp ((s - 2*β*α)^2 / (4 * β)) : ℝ) : ℂ) *
      Complex.exp (-((π^2/β : ℝ):ℂ) * (m:ℂ) ^ 2 + ((2 * π * (α - s / (2 * β))) * m : ℝ) * Complex.I) := by
    intro m
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hre : (∑' m : ℤ, Complex.exp (-((π^2/β : ℝ):ℂ) * (m:ℂ) ^ 2 + ((2 * π * (α - s / (2 * β))) * m : ℝ) * Complex.I)).re =
      ∑' m : ℤ, exp (-(π ^ 2 / β) * (m:ℝ) ^ 2) * cos (2 * π * (α - s / (2 * β)) * m) := by
    rw [Complex.re_tsum (summable_gauss (by positivity) _)]
    refine tsum_congr fun m => ?_
    have : (-((π^2/β : ℝ):ℂ) * (m:ℂ) ^ 2) = ((-(π^2/β) * (m:ℝ)^2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, cexp_re]
  rw [h] at hL
  simp_rw [hR] at hL
  rw [tsum_mul_left] at hL
  have := congrArg Complex.re hL
  rw [Complex.ofReal_re, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul, hre] at this
  rw [this]
  congr 1
  rw [mul_comm (exp _) (√_), mul_assoc, ← exp_add]
  congr 2
  field_simp
  ring
/-- The entropy function near 0. -/
theorem entropy {s : ℝ} (hs : |s| ≤ 3/20) :
    s^2 ≤ (1+s)*log (1+s) + (1-s)*log (1-s) ∧
    (1+s)*log (1+s) + (1-s)*log (1-s) ≤ s^2 + s^4/5 := by
  have ha := abs_le.1 hs
  have h1 := abs_le.1 (abs_log_sub_add_sum_range_le (x := s) (by linarith) 6)
  have h2 := abs_le.1 (abs_log_sub_add_sum_range_le (x := -s) (by rw [abs_neg]; linarith) 6)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h1 h2
  have h7 : |s|^(6+1) / (1 - |s|) ≤ s^6*0.18 := by
    have h0 := abs_nonneg s
    have e6 : |s|^6 = s^6 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    rw [div_le_iff₀ (by linarith), pow_succ, e6]
    nlinarith [show 0 ≤ s^6 by positivity]
  have h6 : 0 ≤ s^6 := by positivity
  have h64 : s^6 ≤ s^4*0.0225 := by
    have : s^2 ≤ 0.0225 := by nlinarith
    nlinarith [show 0 ≤ s^4 by positivity]
  have h86 : s^8 ≤ s^6*0.0225 := by
    have : s^2 ≤ 0.0225 := by nlinarith
    nlinarith
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  set A := log (1 - s)
  set B := log (1 + s)
  have p1 : 0 ≤ 1 + s := by linarith
  have p2 : 0 ≤ 1 - s := by linarith
  norm_num at a1 a2 b1 b2 h7
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (show -(s - s^2/2 + s^3/3 - s^4/4 + s^5/5 - s^6/6) - s^6*0.18 ≤ -B by nlinarith) p1,
      mul_le_mul_of_nonneg_left (show -s - s^2/2 - s^3/3 - s^4/4 - s^5/5 - s^6/6 - s^6*0.18 ≤ A by nlinarith) p2,
      mul_le_mul_of_nonneg_left (show s - s^2/2 + s^3/3 - s^4/4 + s^5/5 - s^6/6 - s^6*0.18 ≤ B by nlinarith) p1]
  · nlinarith [mul_le_mul_of_nonneg_left (show B ≤ s - s^2/2 + s^3/3 - s^4/4 + s^5/5 - s^6/6 + s^6*0.18 by nlinarith) p1,
      mul_le_mul_of_nonneg_left (show A ≤ -s - s^2/2 - s^3/3 - s^4/4 - s^5/5 - s^6/6 + s^6*0.18 by nlinarith) p2]

/-- Log of the symmetric binomial mass, with explicit error. `s = (2 j - N)/N`. -/
theorem log_pmf {N j : ℕ} (hN : 0 < N) {s : ℝ} (hs : |s| ≤ 3/20) (hj : (j:ℝ) = N/2*(1+s)) :
    let H := (1+s)*log (1+s) + (1-s)*log (1-s)
    let G := -(N/2)*H - log (1-s^2)/2 + log (2/(π*N))/2
    G - 0.35/N ≤ log ((N.choose j : ℝ) / 2^N) ∧ log ((N.choose j : ℝ) / 2^N) ≤ G + 1/(12*N) := by
  intro H G
  have ha := abs_le.1 hs
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have p1 : 0 < 1 + s := by linarith
  have p2 : 0 < 1 - s := by linarith
  have hj0 : (0:ℝ) < j := by rw [hj]; positivity
  have hjN : j ≤ N := by
    have : (j:ℝ) ≤ N := by rw [hj]; nlinarith
    exact_mod_cast this
  have hi : ((N - j : ℕ) : ℝ) = N/2*(1-s) := by rw [Nat.cast_sub hjN, hj]; ring
  have hi0 : (0:ℝ) < ((N - j : ℕ) : ℝ) := by rw [hi]; positivity
  have hj1 : j ≠ 0 := by rintro rfl; simp at hj0
  have hi1 : N - j ≠ 0 := by intro h; rw [h] at hi0; simp at hi0
  have e : log ((N.choose j : ℝ) / 2^N) = log (N.factorial:ℝ) - log (j.factorial:ℝ) -
      log ((N-j).factorial:ℝ) - N * log 2 := by
    rw [Nat.cast_choose ℝ hjN, log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow]
    ring
  have l1 : log (j:ℝ) = log N - log 2 + log (1+s) := by
    rw [hj, log_mul (by positivity) (by positivity), log_div (by positivity) (by norm_num)]
  have l2 : log ((N-j:ℕ):ℝ) = log N - log 2 + log (1-s) := by
    rw [hi, log_mul (by positivity) (by positivity), log_div (by positivity) (by norm_num)]
  have l3 : log (1-s^2) = log (1+s) + log (1-s) := by
    rw [← log_mul p1.ne' p2.ne']; congr 1; ring
  have l4 : log (2/(π*N)) = log 2 - log π - log N := by
    rw [log_div (by norm_num) (by positivity), log_mul (by positivity) (by positivity)]; ring
  have l5 : log (2*π) = log 2 + log π := log_mul (by norm_num) (by positivity)
  have uN := log_factorial_le hN.ne'
  have uj := log_factorial_le hj1
  have ui := log_factorial_le hi1
  have dN := Stirling.le_log_factorial_stirling hN.ne'
  have dj := Stirling.le_log_factorial_stirling hj1
  have di := Stirling.le_log_factorial_stirling hi1
  have er : 1/(12*(j:ℝ)) + 1/(12*((N-j:ℕ):ℝ)) ≤ 0.35/N := by
    rw [hj, hi]
    have : 1/(12*((N:ℝ)/2*(1+s))) + 1/(12*((N:ℝ)/2*(1-s))) = (1/(3*(1-s^2)))/N := by
      have : (1:ℝ) - s^2 ≠ 0 := by nlinarith
      field_simp
      ring
    rw [this]
    gcongr
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  rw [l1] at uj dj
  rw [l2] at ui di
  rw [l5] at uN uj ui dN dj di
  have key : (N:ℝ) * log N - N + log N/2 + (log 2 + log π)/2
     - (j * (log N - log 2 + log (1+s)) - j + (log N - log 2 + log (1+s))/2 + (log 2 + log π)/2)
     - (((N-j:ℕ):ℝ) * (log N - log 2 + log (1-s)) - ((N-j:ℕ):ℝ) + (log N - log 2 + log (1-s))/2 + (log 2 + log π)/2)
     - N * log 2 = G := by
    simp only [G, H]
    rw [l3, l4, hj, hi]
    ring
  rw [e]
  constructor <;> linarith
theorem exp_taylor (x : ℝ) (n : ℕ) :
    |exp x - ∑ i ∈ Finset.range n, x^i/(i.factorial : ℝ)| ≤ |x|^n/(n.factorial:ℝ) * exp |x| := by
  have h1 : HasSum (fun m : ℕ => x^(m+n)/((m+n).factorial : ℝ)) (exp x - ∑ i ∈ Finset.range n, x^i/(i.factorial : ℝ)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
    rw [← Real.exp_eq_exp_ℝ] at h
    exact (hasSum_nat_add_iff' n).2 h
  have h3 : HasSum (fun m : ℕ => |x|^n/(n.factorial:ℝ) * (|x|^m/(m.factorial : ℝ))) (|x|^n/(n.factorial:ℝ) * exp |x|) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) |x|
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.mul_left _
  have hle : ∀ m : ℕ, ‖x^(m+n)/((m+n).factorial : ℝ)‖ ≤ |x|^n/(n.factorial:ℝ) * (|x|^m/(m.factorial : ℝ)) := by
    intro m
    have hf : (m.factorial:ℝ) * n.factorial ≤ (m+n).factorial := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add m n)
    have hm : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have hn : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hmn : (0:ℝ) < (m+n).factorial := by exact_mod_cast Nat.factorial_pos (m+n)
    rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hmn]
    have hx : 0 ≤ |x|^(m+n) := by positivity
    calc |x|^(m+n)/((m+n).factorial : ℝ) ≤ |x|^(m+n)/((m.factorial:ℝ) * n.factorial) :=
          div_le_div_of_nonneg_left hx (by positivity) hf
      _ = _ := by rw [pow_add]; field_simp
  rw [← h1.tsum_eq, ← h3.tsum_eq, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded h3 hle |>.trans (le_of_eq h3.tsum_eq.symm)

theorem exp_two (x : ℝ) : exp x - 1 - x ≤ x^2/2 * exp |x| := by
  have h := (le_abs_self _).trans (exp_taylor x 2)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, sq_abs] at h
  norm_num at h
  linarith

/-- Elementary: the exponential of a small perturbation. -/
theorem exp_pert {W E y N : ℝ} (hN : 0 < N) (hE : |E| ≤ (0.6+4.5*y^2+2.5*y^4)/N)
    (hW : W^2/2 ≤ 2.001*y^6/N) (hM : |W|+|E| ≤ 0.2*y^2+0.001) :
    |exp (-2*y^2) * exp (W+E) - exp (-2*y^2)*(1+W)| ≤ 3.3/N * exp (-(1/2)*y^2) := by
  have k1 : |exp W - 1 - W| ≤ W^2/2 * exp |W| := by
    have h0 := add_one_le_exp W
    rw [abs_of_nonneg (by linarith)]
    exact exp_two W
  have k2 : |exp E - 1| ≤ |E| * exp |E| := by
    have h1 := add_one_le_exp E
    have h2 := add_one_le_exp (-E)
    have hp := exp_pos E
    have e : exp E * exp (-E) = 1 := by rw [← exp_add]; simp
    rw [abs_le]
    constructor
    · have : 1 ≤ exp |E| := one_le_exp (abs_nonneg _)
      nlinarith [neg_abs_le E, abs_nonneg E]
    · have h3 : exp E - 1 ≤ E * exp E := by nlinarith
      refine h3.trans ?_
      have h4 : exp E ≤ exp |E| := exp_le_exp.2 (le_abs_self E)
      nlinarith [le_abs_self E, abs_nonneg E]
  have k3 : |exp (W+E) - (1+W)| ≤ exp (|W|+|E|) * (|E| + W^2/2) := by
    have e : exp (W+E) - (1+W) = exp W * (exp E - 1) + (exp W - 1 - W) := by rw [exp_add]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (exp_pos W)]
    have a1 : exp W ≤ exp |W| := exp_le_exp.2 (le_abs_self W)
    have a2 : exp |W| ≤ exp (|W|+|E|) := exp_le_exp.2 (by linarith [abs_nonneg E])
    have b1 : exp W * |exp E - 1| ≤ exp |W| * (|E| * exp |E|) := by gcongr
    have b2 : W^2/2 * exp |W| ≤ W^2/2 * exp (|W|+|E|) := by gcongr
    have b3 : exp |W| * (|E| * exp |E|) = exp (|W|+|E|) * |E| := by rw [exp_add]; ring
    nlinarith
  rw [← mul_sub, abs_mul, abs_of_pos (exp_pos _)]
  have k4 : |E| + W^2/2 ≤ (0.6+4.5*y^2+2.5*y^4+2.001*y^6)/N := by
    have : (0.6+4.5*y^2+2.5*y^4+2.001*y^6)/N = (0.6+4.5*y^2+2.5*y^4)/N + 2.001*y^6/N := by ring
    rw [this]; linarith
  set t := y^2 with ht
  have ht0 : 0 ≤ t := by positivity
  have k5 : 1.002*(0.6+4.5*t+2.5*t^2+2.001*t^3) ≤ 3.3*exp (1.3*t) := by
    have h := Real.sum_le_exp_of_nonneg (x := 1.3*t) (by positivity) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    have : 1.002*(0.6+4.5*t+2.5*t^2+2.001*t^3) ≤ 3.3*(1+1.3*t+0.845*t^2+0.366*t^3+0.119*t^4+0.03*t^5) := by
      nlinarith [sq_nonneg (t-1.2), mul_nonneg ht0 (sq_nonneg (t-1.2)), mul_nonneg ht0 (sq_nonneg (t^2-1.44)), sq_nonneg (t*(t-1.2)), pow_nonneg ht0 3, pow_nonneg ht0 5]
    refine this.trans ?_
    gcongr
    have e13 : (1.3:ℝ) = 13/10 := by norm_num
    rw [e13]
    refine le_trans ?_ h
    nlinarith [pow_nonneg ht0 3, pow_nonneg ht0 4, pow_nonneg ht0 5, pow_nonneg ht0 2]
  have k6 : exp (0.001:ℝ) ≤ 1.002 := by
    have := Real.exp_bound' (x := 0.001) (by norm_num) (by norm_num) (n := 2) (by norm_num)
    refine this.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  calc exp (-2*t) * |exp (W+E) - (1+W)|
      ≤ exp (-2*t) * (exp (0.2*t+0.001) * ((0.6+4.5*t+2.5*y^4+2.001*y^6)/N)) := by
        gcongr
        refine k3.trans ?_
        gcongr
    _ = exp (0.001) * (0.6+4.5*t+2.5*t^2+2.001*t^3) * exp (-1.8*t) / N := by
        have : exp (-1.8*t) * exp 0.001 = exp (-2*t) * exp (0.2*t+0.001) := by
          rw [← exp_add, ← exp_add]; congr 1; ring
        have h4 : y^4 = t^2 := by rw [ht]; ring
        have h6 : y^6 = t^3 := by rw [ht]; ring
        rw [h4, h6]
        linear_combination (-(0.6+4.5*t+2.5*t^2+2.001*t^3)/N) * this
    _ ≤ 1.002 * (0.6+4.5*t+2.5*t^2+2.001*t^3) * exp (-1.8*t) / N := by gcongr
    _ ≤ 3.3*exp (1.3*t) * exp (-1.8*t) / N := by gcongr
    _ = 3.3/N * exp (-(1/2)*t) := by
        have : exp (-(1/2)*t) = exp (1.3*t) * exp (-1.8*t) := by rw [← exp_add]; congr 1; ring
        rw [this]; ring

set_option maxHeartbeats 2000000 in
/-- Local limit theorem with explicit error in the variable `y`. -/
theorem local_limit {N j : ℕ} (hN : 40000 ≤ N) {r y : ℝ} (hr : 0 < r) (hr2 : r^2 = N + 9/4)
    (hy : y^2 ≤ r) (hj : (j:ℝ) = N/2 + (2*r*y+y^2)/2) :
    |√((N+1:ℕ):ℝ) * ((N.choose j : ℝ) / 2^N) -
      √(2/π) * (exp (-2*y^2) * (1 + -(2*r*y^3/N)))| ≤ √(2/π) * (3.3/N * exp (-(1/2)*y^2)) := by
  have hNr : (40000:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hr200 : 200 ≤ r := by nlinarith
  have hya : |y| ≤ r/14 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    nlinarith
  have hyb := abs_le.1 hya
  set s : ℝ := (2*r*y+y^2)/N with hs
  have hrN : r^2 ≤ 1.0001*N := by linarith
  -- |s| small
  have hs2 : s^2 ≤ 4.4*y^2/N := by
    have : s^2 = y^2*(2*r+y)^2/N^2 := by rw [hs]; field_simp
    rw [this, div_le_div_iff₀ (by positivity) hN0]
    have h : (2*r+y)^2 ≤ 4.4*N := by nlinarith
    have : y^2*(2*r+y)^2*N ≤ y^2*(4.4*N)*N := by gcongr
    linarith
  have hyN : y^2/N ≤ 0.0051 := by
    rw [div_le_iff₀ hN0]
    nlinarith
  have hs1 : |s| ≤ 3/20 := by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    have : 4.4*y^2/N = 4.4*(y^2/N) := by ring
    rw [this] at hs2
    norm_num at hs2 hyN ⊢
    linarith
  have hjs : (j:ℝ) = N/2*(1+s) := by rw [hj, hs]; field_simp
  obtain ⟨g1, g2⟩ := log_pmf (by omega) hs1 hjs
  obtain ⟨en1, en2⟩ := entropy hs1
  set H := (1+s)*log (1+s) + (1-s)*log (1-s)
  set L := log ((N.choose j : ℝ) / 2^N)
  have hs22 : s^2 ≤ 0.0225 := by
    have := abs_le.1 hs1
    nlinarith
  have l1 : log (1-s^2) ≤ 0 := log_nonpos (by linarith) (by linarith [sq_nonneg s])
  have l2 : -(1.03*s^2) ≤ log (1-s^2) := by
    have h := one_sub_inv_le_log_of_pos (show 0 < 1-s^2 by linarith)
    refine le_trans ?_ h
    have hp : 0 < 1-s^2 := by linarith
    rw [show 1-(1-s^2)⁻¹ = -(s^2/(1-s^2)) by field_simp; ring, neg_le_neg_iff, div_le_iff₀ hp]
    nlinarith [sq_nonneg s]
  have l3 : 0 ≤ log ((N:ℝ)+1) - log N := sub_nonneg.2 (log_le_log hN0 (by linarith))
  have l4 : log ((N:ℝ)+1) - log N ≤ 1/N := by
    rw [← log_div (by positivity) hN0.ne']
    have := log_le_sub_one_of_pos (show 0 < ((N:ℝ)+1)/N by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp; ring
  have hjle : j ≤ N := by
    have := abs_le.1 hs1
    have : (j:ℝ) ≤ N := by rw [hjs]; nlinarith
    exact_mod_cast this
  have hch : (0:ℝ) < (N.choose j : ℝ) / 2^N := by
    have : 0 < N.choose j := Nat.choose_pos hjle
    positivity
  set W : ℝ := -(2*r*y^3/N) with hW
  set E : ℝ := (log ((N:ℝ)+1) - log N)/2 + (L - (log 2 - log π - log N)/2) + 2*y^2 - W with hE
  have l5 : log (2/(π*N)) = log 2 - log π - log N := by
    rw [log_div (by norm_num) (by positivity), log_mul (by positivity) (by positivity)]; ring
  have hexp : √((N+1:ℕ):ℝ) * ((N.choose j : ℝ) / 2^N) = √(2/π) * (exp (-2*y^2) * exp (W+E)) := by
    have e1 : √((N+1:ℕ):ℝ) = exp (log ((N:ℝ)+1)/2) := by
      push_cast
      rw [← log_sqrt (by positivity), exp_log (by positivity)]
    have e2 : √(2/π) = exp ((log 2 - log π)/2) := by
      rw [← log_div (by norm_num) (by positivity), ← log_sqrt (by positivity), exp_log (by positivity)]
    rw [e1, e2, ← exp_log hch, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    rw [hE]; ring
  have ident : (N:ℝ)/2*s^2 = 2*y^2 + 4.5*y^2/N - W + y^4/(2*N) := by
    have : (N:ℝ)/2*s^2 = (4*r^2*y^2 + 4*r*y^3 + y^4)/(2*N) := by rw [hs]; field_simp; ring
    rw [this, hr2, hW]; field_simp; ring
  have hs4 : (N:ℝ)/2*(s^4/5) ≤ 2*y^4/N := by
    have h4 : s^4 ≤ (4.4*y^2/N)^2 := by
      have : s^4 = (s^2)^2 := by ring
      rw [this]; gcongr
    calc (N:ℝ)/2*(s^4/5) ≤ N/2*((4.4*y^2/N)^2/5) := by gcongr
      _ = 1.936*y^4/N := by field_simp; ring
      _ ≤ 2*y^4/N := by gcongr; norm_num
  have hEb : |E| ≤ (0.6+4.5*y^2+2.5*y^4)/N := by
    have x1 : (N:ℝ)/2*s^2 ≤ N/2*H := by gcongr
    have x2 : (N:ℝ)/2*H ≤ N/2*s^2 + N/2*(s^4/5) := by
      have : (N:ℝ)/2*H ≤ N/2*(s^2+s^4/5) := by gcongr
      linarith
    rw [l5] at g1 g2
    have y2 : 0 ≤ y^2/N := by positivity
    have y4 : 0 ≤ y^4/N := by positivity
    have n1 : 0 < 1/(N:ℝ) := by positivity
    have r1 : (0.6+4.5*y^2+2.5*y^4)/N = 0.6*(1/N)+4.5*(y^2/N)+2.5*(y^4/N) := by ring
    have r2 : 4.5*y^2/N = 4.5*(y^2/N) := by ring
    have r3 : y^4/(2*N) = 0.5*(y^4/N) := by ring
    have r4 : 2*y^4/N = 2*(y^4/N) := by ring
    have r5 : 0.35/(N:ℝ) = 0.35*(1/N) := by ring
    have r6 : 1/(12*(N:ℝ)) = 1/12*(1/N) := by field_simp
    have r7 : 4.4*y^2/N = 4.4*(y^2/N) := by ring
    rw [r2, r3] at ident
    rw [r4] at hs4
    rw [r5] at g1
    rw [r6] at g2
    rw [r7] at hs2
    rw [r1, abs_le, hE]
    constructor <;> norm_num at * <;> linarith
  have hy6 : r^2/N ≤ 1.0001 := by rw [div_le_iff₀ hN0]; exact hrN
  have hWb : W^2/2 ≤ 2.001*y^6/N := by
    have : W^2/2 = 2*(r^2/N)*y^6/N := by rw [hW]; field_simp
    rw [this]; gcongr; linarith
  have hsum : |W|+|E| ≤ 0.2*y^2+0.001 := by
    have w1 : |W| ≤ 0.143*y^2 := by
      have e : |W| = (2*r*|y|/N)*y^2 := by
        rw [hW, abs_neg, abs_div, abs_mul, abs_of_pos hN0, abs_of_pos (show 0 < 2*r by positivity), abs_pow]
        have : |y|^3 = (|y|)*y^2 := by rw [← sq_abs y]; ring
        rw [this]; ring
      rw [e]; gcongr
      rw [div_le_iff₀ hN0]
      nlinarith
    have w2 : (0.6+4.5*y^2+2.5*y^4)/N ≤ 0.02*y^2 + 0.001 := by
      rw [div_le_iff₀ hN0]
      have : y^4 ≤ y^2*r := by nlinarith [sq_nonneg y]
      have : r ≤ N*0.0051 := by nlinarith
      nlinarith [sq_nonneg y]
    linarith [sq_nonneg y]
  have := exp_pert hN0 hEb hWb hsum
  rw [hexp, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  gcongr
/-- The dual theta sum is its first two terms up to `4 e^{-4A}`. -/
theorem theta_bound {A : ℝ} (hA : 1 ≤ A) (θ : ℝ) :
    |∑' m : ℤ, exp (-A * (m:ℝ)^2) * cos (θ * m) - (1 + 2 * exp (-A) * cos θ)| ≤ 4 * exp (-(4*A)) := by
  set f : ℤ → ℝ := fun m => exp (-A * (m:ℝ)^2) * cos (θ * m) with hf
  have hq : exp (-A) ≤ 1/2 := by
    have h1 : exp (-A) ≤ exp (-1) := exp_le_exp.2 (by linarith)
    have := exp_neg_one_lt_d9
    linarith
  have hq0 := exp_pos (-A)
  have hb : ∀ n : ℕ, ‖f (n+2 : ℕ)‖ ≤ exp (-(4*A)) * exp (-A)^n := by
    intro n
    rw [hf]
    simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    have h1 : exp (-A * (((n+2:ℕ):ℤ):ℝ)^2) ≤ exp (-(4*A)) * exp (-A)^n := by
      rw [← exp_nat_mul, ← exp_add]
      apply exp_le_exp.2
      push_cast
      have : (0:ℝ) ≤ n := by positivity
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ A) this, mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ A) this) this]
    calc _ ≤ exp (-A * (((n+2:ℕ):ℤ):ℝ)^2) * 1 := by gcongr; exact abs_cos_le_one _
      _ ≤ _ := by rw [mul_one]; exact h1
  have hg : HasSum (fun n : ℕ => exp (-(4*A)) * exp (-A)^n) (exp (-(4*A)) * (1 - exp (-A))⁻¹) :=
    (hasSum_geometric_of_lt_one hq0.le (by linarith)).mul_left _
  have s2 : Summable fun n : ℕ => f (n+2 : ℕ) := Summable.of_norm_bounded hg.summable hb
  have s0 : Summable fun n : ℕ => f (n:ℤ) := (summable_nat_add_iff 2).1 s2
  have s1 : Summable fun n : ℕ => f ((n+1 : ℕ):ℤ) := (summable_nat_add_iff 1).2 s0
  have ev : ∀ m, f (-m) = f m := by
    intro m; simp only [hf]; push_cast
    rw [neg_sq, mul_neg, cos_neg]
  have sn : (fun n : ℕ => f (-((n:ℤ)+1))) = fun n : ℕ => f ((n+1:ℕ):ℤ) := by
    ext n; rw [ev]; push_cast; rfl
  have e1 : ∑' m : ℤ, f m = ∑' n : ℕ, f (n:ℤ) + ∑' n : ℕ, f (-((n:ℤ)+1)) :=
    tsum_of_nat_of_neg_add_one s0 (by rw [sn]; exact s1)
  have e2 : ∑' n : ℕ, f (n:ℤ) = f 0 + ∑' n : ℕ, f ((n+1:ℕ):ℤ) := by
    rw [s0.tsum_eq_zero_add]; rfl
  have e3 : ∑' n : ℕ, f ((n+1:ℕ):ℤ) = f 1 + ∑' n : ℕ, f ((n+2:ℕ):ℤ) := by
    rw [s1.tsum_eq_zero_add]; rfl
  have f0 : f 0 = 1 := by simp [hf]
  have f1 : f 1 = exp (-A) * cos θ := by simp [hf]
  have hT : ‖∑' n : ℕ, f ((n+2:ℕ):ℤ)‖ ≤ exp (-(4*A)) * (1 - exp (-A))⁻¹ := tsum_of_norm_bounded hg hb
  have hi : (1 - exp (-A))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hT2 : |∑' n : ℕ, f ((n+2:ℕ):ℤ)| ≤ 2 * exp (-(4*A)) := by
    rw [← Real.norm_eq_abs]; refine hT.trans ?_
    nlinarith [exp_pos (-(4*A))]
  rw [e1, sn, e2, e3, f0, f1]
  rw [show (1 + (exp (-A) * cos θ + ∑' n : ℕ, f ((n+2:ℕ):ℤ)) + (exp (-A) * cos θ + ∑' n : ℕ, f ((n+2:ℕ):ℤ)) - (1 + 2 * exp (-A) * cos θ)) = 2 * ∑' n : ℕ, f ((n+2:ℕ):ℤ) by ring,
    abs_mul, abs_two]
  linarith

theorem summ_half (α : ℝ) : Summable fun k : ℤ => exp (-(1/2) * ((k:ℝ)+α)^2) := by
  have h1 : Summable fun k : ℤ => exp (-(1/4) * |(k:ℝ)|) := by
    have h : Summable fun n : ℕ => exp (-(1/4) * (n:ℝ)) := by
      have := Real.summable_exp_nat_mul_iff.2 (show (-(1/4):ℝ) < 0 by norm_num)
      exact this.congr fun n => by ring_nf
    refine Summable.of_nat_of_neg ?_ ?_
    · exact h.congr fun n => by simp
    · exact h.congr fun n => by simp
  refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (fun k => ?_) (h1.mul_left (exp (α^2/2+1/4)))
  rw [← exp_add]
  apply exp_le_exp.2
  have : |(k:ℝ)| ≤ (k:ℝ)^2 := by
    have h : |k| ≤ k^2 := by rw [← sq_abs]; exact Int.le_self_sq _
    have := (Int.cast_le (R := ℝ)).2 h
    push_cast at this; exact this
  nlinarith [sq_nonneg ((k:ℝ)+2*α)]

theorem pi_half : 4.9345 ≤ π^2/2 := by nlinarith [pi_gt_d4]
theorem q_le : exp (-(π^2/2)) ≤ 0.0072 := by
  have h1 : exp (-(π^2/2)) ≤ exp (-4.9345) := exp_le_exp.2 (by linarith [pi_half])
  have h2 : exp (-4.9345:ℝ) = exp 0.0655 * (exp 1 ^ 5)⁻¹ := by
    rw [← exp_nat_mul, ← exp_neg, ← exp_add]; norm_num
  have h3 : exp (0.0655:ℝ) ≤ 1.0678 := by
    have := Real.exp_bound' (x := 0.0655) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    refine this.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h4 : (148.4:ℝ) ≤ exp 1 ^ 5 := by
    calc (148.4:ℝ) ≤ 2.71828^5 := by norm_num
      _ ≤ _ := by gcongr; linarith [exp_one_gt_d9]
  rw [h2] at h1
  refine h1.trans ?_
  calc _ ≤ 1.0678 * (148.4:ℝ)⁻¹ := by gcongr
    _ ≤ _ := by norm_num
theorem eps_le {A : ℝ} (h : 19.7 ≤ 4*A) : 4 * exp (-(4*A)) ≤ 2e-8 := by
  have h1 : exp (-(4*A)) ≤ exp (-19.7) := exp_le_exp.2 (by linarith)
  have h2 : exp (-19.7:ℝ) = exp 0.3 * (exp 1 ^ 20)⁻¹ := by
    rw [← exp_nat_mul, ← exp_neg, ← exp_add]; norm_num
  have h3 : exp (0.3:ℝ) ≤ 1.4 := by
    have := Real.exp_bound' (x := 0.3) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    refine this.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h4 : (4.8e8:ℝ) ≤ exp 1 ^ 20 := by
    calc (4.8e8:ℝ) ≤ 2.71828^20 := by norm_num
      _ ≤ _ := by gcongr; linarith [exp_one_gt_d9]
  have : exp (0.3:ℝ) * (exp 1 ^ 20)⁻¹ ≤ 1.4 * (4.8e8:ℝ)⁻¹ := by gcongr
  have h5 : 1.4 * (4.8e8:ℝ)⁻¹ ≤ 5e-9 := by norm_num
  rw [h2] at h1
  have h6 : exp (-(4*A)) ≤ 5e-9 := h1.trans (this.trans h5)
  calc 4 * exp (-(4*A)) ≤ 4 * 5e-9 := by gcongr
    _ = 2e-8 := by norm_num

theorem sum_half (α : ℝ) : ∑' k : ℤ, exp (-(1/2) * ((k:ℝ)+α)^2) ≤ √(2*π) * 1.001 := by
  have h := poisson (show (0:ℝ) < 1/2 by norm_num) α 0
  have hA : 19 ≤ π^2/(1/2) := by nlinarith [pi_half]
  have ht := (abs_le.1 (theta_bound (A := π^2/(1/2)) (by linarith) (2*π*(α - 0/(2*(1/2)))))).2
  have hc := cos_le_one (2*π*(α - 0/(2*(1/2))))
  have h1 : exp (-(π^2/(1/2))) ≤ 0.0001 := by
    have : exp (-(π^2/(1/2))) = exp (-(π^2/2))^4 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [this]
    calc _ ≤ (0.0072:ℝ)^4 := by gcongr; exact q_le
      _ ≤ _ := by norm_num
  have h2 := eps_le (A := π^2/(1/2)) (by linarith)
  have h0 := exp_pos (-(π^2/(1/2)))
  simp only [zero_mul, add_zero] at h
  rw [h, show π/(1/2) = 2*π by ring]
  norm_num
  norm_num at ht h1 h2 hc h0
  gcongr
  nlinarith
theorem summ_tilt (α s : ℝ) : Summable fun k : ℤ => exp (-2 * ((k:ℝ)+α)^2 + s*((k:ℝ)+α)) := by
  refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (fun k => ?_) ((summ_half α).mul_left (exp (s^2)))
  rw [← exp_add]
  apply exp_le_exp.2
  nlinarith [sq_nonneg (s - ((k:ℝ)+α)), sq_nonneg (s + ((k:ℝ)+α)), sq_nonneg ((k:ℝ)+α)]

noncomputable def P (α s : ℝ) : ℝ := ∑' k : ℤ, exp (-2 * ((k:ℝ)+α)^2 + s*((k:ℝ)+α))

theorem P_diff (α s : ℝ) : ∃ e, |e| ≤ 4e-8 ∧ P α s - P α (-s) =
    √(π/2) * exp (s^2/8) * (4 * exp (-(π^2/2)) * sin (2*π*α) * sin (π*s/2) + e) := by
  have h1 := poisson (show (0:ℝ) < 2 by norm_num) α s
  have h2 := poisson (show (0:ℝ) < 2 by norm_num) α (-s)
  have hA := pi_half
  have t1 := theta_bound (A := π^2/2) (by linarith) (2*π*(α - s/(2*2)))
  have t2 := theta_bound (A := π^2/2) (by linarith) (2*π*(α - (-s)/(2*2)))
  have he := eps_le (A := π^2/2) (by linarith)
  set T1 := ∑' m : ℤ, exp (-(π ^ 2 / 2) * (m:ℝ) ^ 2) * cos (2 * π * (α - s / (2 * 2)) * m)
  set T2 := ∑' m : ℤ, exp (-(π ^ 2 / 2) * (m:ℝ) ^ 2) * cos (2 * π * (α - (-s) / (2 * 2)) * m)
  set q := exp (-(π^2/2))
  refine ⟨T1 - T2 - 4*q*sin (2*π*α) * sin (π*s/2), ?_, ?_⟩
  · have c1 : cos (2*π*(α - s/(2*2))) = cos (2*π*α)*cos (π*s/2) + sin (2*π*α)*sin (π*s/2) := by
      rw [← cos_sub]; congr 1; ring
    have c2 : cos (2*π*(α - (-s)/(2*2))) = cos (2*π*α)*cos (π*s/2) - sin (2*π*α)*sin (π*s/2) := by
      rw [← cos_add]; congr 1; ring
    rw [c1] at t1
    rw [c2] at t2
    have a1 := abs_le.1 (t1.trans he)
    have a2 := abs_le.1 (t2.trans he)
    norm_num at a1 a2 ⊢
    rw [abs_le]
    constructor <;> nlinarith
  · have e1 : P α s = √(π/2) * exp (s^2/8) * T1 := by
      rw [P, h1]; norm_num
    have e2 : P α (-s) = √(π/2) * exp (s^2/8) * T2 := by
      rw [P, h2]; norm_num
    rw [e1, e2]; ring

theorem pow5 (t : ℝ) (z : ℝ) (hz : 0 ≤ z) (ht : t = z^2) : z^5 ≤ 0.45 * exp (1.4*t) := by
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have h := Real.sum_le_exp_of_nonneg (x := 1.4*t) (by positivity) 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  have h1 : z ≤ (t+1.8)*0.3728 := by rw [ht]; nlinarith [sq_nonneg (z-1.3416)]
  have h2 : z^5 = t^2*z := by rw [ht]; ring
  have h3 : z^5 ≤ t^2*((t+1.8)*0.3728) := by rw [h2]; gcongr
  have h4 : t^2*((t+1.8)*0.3728) ≤ 0.45*(1+1.4*t+0.98*t^2+0.457*t^3+0.16*t^4) := by
    nlinarith [sq_nonneg (t-1.8), mul_nonneg ht0 (sq_nonneg (t-1.8)), sq_nonneg (t*(t-1.8)), pow_nonneg ht0 3]
  refine h3.trans (h4.trans ?_)
  gcongr
  refine le_trans ?_ h
  norm_num
  nlinarith [pow_nonneg ht0 3, pow_nonneg ht0 4, pow_nonneg ht0 5, pow_nonneg ht0 2]

/-- `e^{2z}-e^{-2z}-2e^z+2e^{-z} = 2z^3 + O(z^5)`. -/
theorem sinh_comb (z : ℝ) : |exp (2*z) - exp (-(2*z)) - 2*exp z + 2*exp (-z) - 2*z^3| ≤ 0.57*|z|^5*exp (2*|z|) := by
  have h1 := exp_taylor (2*z) 5
  have h2 := exp_taylor (-(2*z)) 5
  have h3 := exp_taylor z 5
  have h4 := exp_taylor (-z) 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg, abs_mul, abs_two] at h1 h2 h3 h4
  have h5 : exp |z| ≤ exp (2*|z|) := exp_le_exp.2 (by linarith [abs_nonneg z])
  have h6 : |z|^5 * exp |z| ≤ |z|^5 * exp (2*|z|) := by gcongr
  have h7 : 0 ≤ |z|^5 * exp (2*|z|) := by positivity
  have e1 : (2*|z|)^5 = 32*|z|^5 := by ring
  rw [e1] at h1 h2
  norm_num at h1 h2 h3 h4
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 h2
  have a3 := abs_le.1 h3
  have a4 := abs_le.1 h4
  norm_num
  rw [abs_le]
  constructor <;> nlinarith

theorem trig_num : |exp ((1/5)^2/8) * sin (π*(1/5)/2) - 2*(exp ((1/10)^2/8) * sin (π*(1/10)/2))| ≤ 0.00274 := by
  set x := π*(1/10)/2 with hx
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  have x1 : 0.157 ≤ x := by rw [hx]; linarith
  have x2 : x ≤ 0.15708 := by rw [hx]; linarith
  have e : π*(1/5)/2 = 2*x := by rw [hx]; ring
  rw [e, sin_two_mul]
  have s1 : sin x ≤ x := sin_le (by linarith)
  have s0 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have c := abs_le.1 (cos_bound (x := x) (by rw [abs_of_nonneg (by linarith)]; linarith))
  rw [abs_of_nonneg (show 0 ≤ x by linarith)] at c
  have x4 : x^4 ≤ 0.00061 := by calc x^4 ≤ 0.15708^4 := by gcongr
                                   _ ≤ _ := by norm_num
  have x22 : x^2 ≤ 0.024675 := by nlinarith
  have x21 : 0.024649 ≤ x^2 := by nlinarith
  have a1 : exp ((1/5:ℝ)^2/8) ≤ 1.005013 := by
    have := Real.exp_bound' (x := (1/5)^2/8) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    refine this.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have a2 : 1.005 ≤ exp ((1/5:ℝ)^2/8) := by have := add_one_le_exp ((1/5:ℝ)^2/8); norm_num at this ⊢; linarith
  have b2 : 1.00125 ≤ exp ((1/10:ℝ)^2/8) := by have := add_one_le_exp ((1/10:ℝ)^2/8); norm_num at this ⊢; linarith
  have b1 : exp ((1/10:ℝ)^2/8) ≤ 1.001251 := by
    have := Real.exp_bound' (x := (1/10)^2/8) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    refine this.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  set U := exp ((1/5:ℝ)^2/8)
  set V := exp ((1/10:ℝ)^2/8)
  have cl : 0.98762 ≤ cos x := by linarith [c.1]
  have cu : cos x ≤ 0.98771 := by linarith [c.2]
  have d1 : U*cos x - V ≤ 0 := by nlinarith
  have d2 : -0.0087 ≤ U*cos x - V := by nlinarith
  have : U*(2*sin x*cos x) - 2*(V*sin x) = 2*sin x*(U*cos x - V) := by ring
  have m := mul_le_mul (show 2*sin x ≤ 0.31416 by linarith) (show -(U*cos x - V) ≤ 0.0087 by linarith)
    (by linarith) (by norm_num)
  have m0 : 2*sin x*(U*cos x - V) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) d1
  rw [this, abs_le]
  norm_num at m ⊢
  constructor <;> linarith

/-- The cubic lattice sum is small. -/
theorem cubic (α : ℝ) :
    (Summable fun k : ℤ => ((k:ℝ)+α)^3 * exp (-2*((k:ℝ)+α)^2)) ∧
    |∑' k : ℤ, ((k:ℝ)+α)^3 * exp (-2*((k:ℝ)+α)^2)| ≤ 0.054 := by
  set y : ℤ → ℝ := fun k => (k:ℝ)+α with hy
  set R : ℤ → ℝ := fun k => exp (-2*(y k)^2 + (1/5)*y k) - exp (-2*(y k)^2 + -(1/5)*y k)
      - 2*exp (-2*(y k)^2 + (1/10)*y k) + 2*exp (-2*(y k)^2 + -(1/10)*y k) with hR
  have hRs : HasSum R (P α (1/5) - P α (-(1/5)) - 2*P α (1/10) + 2*P α (-(1/10))) :=
    (((summ_tilt α (1/5)).hasSum.sub (summ_tilt α (-(1/5))).hasSum).sub
      ((summ_tilt α (1/10)).hasSum.mul_left 2)).add ((summ_tilt α (-(1/10))).hasSum.mul_left 2)
  have hpt : ∀ k, |R k - 0.002 * ((y k)^3 * exp (-2*(y k)^2))| ≤ 2.9e-6 * exp (-(1/2)*(y k)^2) := by
    intro k
    set v := y k
    have h := sinh_comb (v/10)
    have e1 : R k - 0.002 * (v^3 * exp (-2*v^2)) = exp (-2*v^2) *
        (exp (2*(v/10)) - exp (-(2*(v/10))) - 2*exp (v/10) + 2*exp (-(v/10)) - 2*(v/10)^3) := by
      simp only [hR]
      rw [exp_add, exp_add, exp_add, exp_add]
      rw [show 1/5*v = 2*(v/10) by ring, show -(1/5)*v = -(2*(v/10)) by ring, show 1/10*v = v/10 by ring,
        show -(1/10)*v = -(v/10) by ring]
      ring
    rw [e1, abs_mul, abs_of_pos (exp_pos _)]
    have h5 := pow5 (v^2) |v| (abs_nonneg _) (sq_abs v).symm
    have e2 : |v/10| = |v|/10 := by rw [abs_div]; norm_num
    rw [e2] at h
    have h6 : exp (2*(|v|/10)) ≤ exp (0.1+0.1*v^2) := exp_le_exp.2 (by nlinarith [sq_nonneg (|v|-1), sq_abs v])
    have h7 : exp (0.1:ℝ) ≤ 1.106 := by
      have := Real.exp_bound' (x := 0.1) (by norm_num) (by norm_num) (n := 3) (by norm_num)
      refine this.trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    calc exp (-2*v^2) * _ ≤ exp (-2*v^2) * (0.57*(|v|/10)^5*exp (0.1+0.1*v^2)) := by
          gcongr; exact h.trans (by gcongr)
      _ = 0.57e-5*|v|^5 * exp 0.1 * exp (-1.9*v^2) := by
          have : exp (-1.9*v^2) * exp 0.1 = exp (-2*v^2) * exp (0.1+0.1*v^2) := by
            rw [← exp_add, ← exp_add]; congr 1; ring
          linear_combination (-(0.57e-5*|v|^5)) * this
      _ ≤ 0.57e-5*(0.45*exp (1.4*v^2)) * 1.106 * exp (-1.9*v^2) := by gcongr
      _ = 0.57e-5*0.45*1.106 * exp (-(1/2)*v^2) := by
          have : exp (-(1/2)*v^2) = exp (1.4*v^2) * exp (-1.9*v^2) := by rw [← exp_add]; congr 1; ring
          rw [this]; ring
      _ ≤ _ := by gcongr; norm_num
  have hds : Summable fun k => R k - 0.002 * ((y k)^3 * exp (-2*(y k)^2)) :=
    Summable.of_norm_bounded ((summ_half α).mul_left 2.9e-6) hpt
  have hcs : Summable fun k => (y k)^3 * exp (-2*(y k)^2) := by
    have := (hRs.summable.sub hds).mul_left 500
    refine this.congr fun k => ?_
    ring
  refine ⟨hcs, ?_⟩
  have hb : |∑' k, (R k - 0.002 * ((y k)^3 * exp (-2*(y k)^2)))| ≤ 2.9e-6 * (√(2*π)*1.001) := by
    have h := tsum_of_norm_bounded ((summ_half α).mul_left 2.9e-6).hasSum
      (f := fun k => R k - 0.002 * ((y k)^3 * exp (-2*(y k)^2))) (fun k => by rw [Real.norm_eq_abs]; exact hpt k)
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    rw [tsum_mul_left]
    gcongr
    exact sum_half α
  rw [hRs.summable.tsum_sub (hcs.mul_left 0.002), tsum_mul_left, hRs.tsum_eq] at hb
  set C := ∑' k, (y k)^3 * exp (-2*(y k)^2)
  obtain ⟨e1, he1, d1⟩ := P_diff α (1/5)
  obtain ⟨e2, he2, d2⟩ := P_diff α (1/10)
  have tn := trig_num
  set U := exp ((1/5:ℝ)^2/8)
  set V := exp ((1/10:ℝ)^2/8)
  set q := exp (-(π^2/2))
  have hq : q ≤ 0.0072 := q_le
  have hq0 : 0 < q := exp_pos _
  have hU : U ≤ 1.1 := by
    have : U ≤ exp 0.05 := exp_le_exp.2 (by norm_num)
    have h2 := Real.exp_bound' (x := 0.05) (by norm_num) (by norm_num) (n := 2) (by norm_num)
    refine this.trans (h2.trans ?_)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hV : V ≤ 1.1 := by
    have : V ≤ exp 0.05 := exp_le_exp.2 (by norm_num)
    have h2 := Real.exp_bound' (x := 0.05) (by norm_num) (by norm_num) (n := 2) (by norm_num)
    refine this.trans (h2.trans ?_)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hU0 : 0 < U := exp_pos _
  have hV0 : 0 < V := exp_pos _
  have r1 : √(π/2) ≤ 1.2534 := by
    rw [sqrt_le_iff]; exact ⟨by norm_num, by nlinarith [pi_lt_d4]⟩
  have r2 : √(2*π) ≤ 2.5067 := by
    rw [sqrt_le_iff]; exact ⟨by norm_num, by nlinarith [pi_lt_d4]⟩
  have hD : |P α (1/5) - P α (-(1/5)) - 2*P α (1/10) + 2*P α (-(1/10))| ≤ 9.92e-5 := by
    have : P α (1/5) - P α (-(1/5)) - 2*P α (1/10) + 2*P α (-(1/10)) =
        √(π/2) * (4*q*sin (2*π*α) * (U*sin (π*(1/5)/2) - 2*(V*sin (π*(1/10)/2))) + (U*e1 - 2*(V*e2))) := by
      linear_combination d1 - 2*d2
    rw [this, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    have m1 : |4*q*sin (2*π*α) * (U*sin (π*(1/5)/2) - 2*(V*sin (π*(1/10)/2)))| ≤ 4*0.0072*1*0.00274 := by
      rw [abs_mul, abs_mul, abs_of_pos (show 0 < 4*q by positivity)]
      gcongr
      exact abs_sin_le_one _
    have m2 : |U*e1 - 2*(V*e2)| ≤ 1.4e-7 := by
      have b1 : |U*e1| ≤ 1.1*4e-8 := by rw [abs_mul, abs_of_pos hU0]; gcongr
      have b2 : |V*e2| ≤ 1.1*4e-8 := by rw [abs_mul, abs_of_pos hV0]; gcongr
      have := abs_le.1 b1
      have := abs_le.1 b2
      norm_num at *
      rw [abs_le]; constructor <;> linarith
    have m3 := (abs_add_le _ _).trans (add_le_add m1 m2)
    refine (mul_le_mul r1 m3 (abs_nonneg _) (by norm_num)).trans ?_
    norm_num
  have a1 := abs_le.1 hb
  have a2 := abs_le.1 hD
  show |C| ≤ 0.054
  rw [abs_le]
  norm_num at a1 a2 r2 ⊢
  constructor <;> linarith
open Finset
/-- The summand of `b (N+1)`, indexed by all integers. -/
noncomputable def p (N : ℕ) (k : ℤ) : ℝ :=
  if 1 ≤ k then √((N+1:ℕ):ℝ) * ((N.choose (tri k.toNat - 1) : ℝ) / 2^N) else 0

theorem p_nonneg (N : ℕ) (k : ℤ) : 0 ≤ p N k := by unfold p; split_ifs <;> positivity

def emb : ℕ ↪ ℤ := ⟨fun k => (k:ℤ)+1, fun a b h => by simpa using h⟩

theorem emb_apply (k : ℕ) : emb k = (k:ℤ)+1 := rfl

theorem p_emb (N k : ℕ) : p N (emb k) = √((N+1:ℕ):ℝ) * ((N.choose (tri (k+1) - 1) : ℝ) / 2^N) := by
  have h1 : (1:ℤ) ≤ (k:ℤ)+1 := by omega
  have h2 : ((k:ℤ)+1).toNat = k+1 := by omega
  rw [emb_apply, p, if_pos h1, h2]

theorem p_zero (N : ℕ) (k : ℤ) (h : k ∉ (range (N+1)).map emb) : p N k = 0 := by
  unfold p
  split_ifs with h1
  · have : N + 1 < k.toNat := by
      by_contra hc
      apply h
      rw [mem_map]
      exact ⟨k.toNat - 1, by rw [mem_range]; omega, by rw [emb_apply]; omega⟩
    have h2 := two_tri k.toNat
    have h3 : N < tri k.toNat - 1 := by
      have : 2*k.toNat ≤ 2 * tri k.toNat := by rw [h2]; nlinarith
      omega
    rw [Nat.choose_eq_zero_of_lt h3]; simp
  · rfl

theorem p_sum (N : ℕ) : HasSum (p N) (b (N+1)) := by
  have h : HasSum (p N) (∑ k ∈ (range (N+1)).map emb, p N k) := hasSum_sum_of_ne_finset_zero (p_zero N)
  convert h using 1
  rw [sum_map, sum_congr rfl fun k _ => p_emb N k, ← mul_sum, ← sum_div]
  simp only [b, a, Nat.add_sub_cancel]
  push_cast; ring

/-- Contribution of the summands far from the centre. -/
theorem p_tail {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 < r) (hr2 : r^2 = N + 9/4) :
    ∃ T, T ≤ 2 * √((N+1:ℕ):ℝ) * exp (-(r/2)) ∧
      HasSum (fun k : ℤ => if ((k:ℝ) + (1/2 - r))^2 ≤ r then 0 else p N k) T := by
  classical
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  refine ⟨∑ k ∈ (range (N+1)).map emb, if ((k:ℝ) + (1/2 - r))^2 ≤ r then 0 else p N k, ?_, ?_⟩
  · rw [sum_map]
    have e : ∀ k ∈ range (N+1), (if (((emb k : ℤ):ℝ) + (1/2 - r))^2 ≤ r then 0 else p N (emb k)) =
        if ¬ (((emb k : ℤ):ℝ) + (1/2 - r))^2 ≤ r then √((N+1:ℕ):ℝ) / 2^N * (N.choose (tri (k+1) - 1) : ℝ) else 0 := by
      intro k _
      rw [p_emb]
      split_ifs <;> first | rfl | ring
    rw [sum_congr rfl e, ← sum_filter, ← mul_sum]
    have ht := tail_two N hN (√(r^3)/2) (by positivity)
      ((range (N+1)).filter fun k => ¬ (((emb k : ℤ):ℝ) + (1/2 - r))^2 ≤ r) (fun k => tri (k+1) - 1) idx_inj.injOn (by
        intro k hk
        have h := not_le.1 (mem_filter.1 hk).2
        have ek : ((emb k : ℤ):ℝ) = (k:ℝ)+1 := by rw [emb_apply]; push_cast; ring
        rw [ek] at h
        set y := (k:ℝ)+1+(1/2-r) with hy
        have hk0 : (0:ℝ) ≤ k := by positivity
        have tp := tri_pos (show 1 ≤ k+1 by omega)
        have t2 : (2:ℝ) * tri (k+1) = (k+1)*(k+1+1) := by exact_mod_cast two_tri (k+1)
        show √(r^3)/2 ≤ |((tri (k+1) - 1 : ℕ):ℝ) - N/2|
        have eu : ((tri (k+1) - 1 : ℕ):ℝ) - N/2 = y*(2*r+y)/2 := by
          rw [Nat.cast_sub tp, hy]
          push_cast
          linear_combination t2/2 + hr2/2
        rw [eu, abs_div, abs_two]
        gcongr
        refine sqrt_le_iff.2 ⟨abs_nonneg _, ?_⟩
        rw [sq_abs, mul_pow]
        have h2 : r ≤ 2*r+y := by rw [hy]; linarith
        have h3 : r^2 ≤ (2*r+y)^2 := by gcongr
        calc r^3 = r * r^2 := by ring
          _ ≤ y^2*(2*r+y)^2 := by gcongr)
    have hex : exp (-2*(√(r^3)/2)^2/N) ≤ exp (-(r/2)) := by
      apply exp_le_exp.2
      rw [div_pow, sq_sqrt (by positivity), div_le_iff₀ hNr]
      have : r^3 = r*(N+9/4) := by rw [← hr2]; ring
      rw [this]; nlinarith
    have hp : (0:ℝ) < 2^N := by positivity
    calc _ ≤ √((N+1:ℕ):ℝ) / 2^N * (2 * (2^N * exp (-2*(√(r^3)/2)^2/N))) := by gcongr
      _ ≤ √((N+1:ℕ):ℝ) / 2^N * (2 * (2^N * exp (-(r/2)))) := by gcongr
      _ = _ := by field_simp
  · refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
    rw [p_zero N k hk]; simp

theorem gauss_out {y r c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 0.01) (h : r < y^2) :
    exp (-2*y^2) * (1 + c*|y|^3) ≤ 2*exp (-r) * exp (-(1/2)*y^2) := by
  have h1 : 1 + c*|y|^3 ≤ 2*exp (y^2/2) := by
    have h2 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ y^2/2 by positivity)
    have h3 : |y|^3 ≤ 1 + (y^2)^2 := by
      have : y^2 = |y|^2 := (sq_abs y).symm
      rw [this]
      have := abs_nonneg y
      nlinarith [sq_nonneg (|y|-1), sq_nonneg (|y|^2-|y|), mul_nonneg this (sq_nonneg (|y|-1))]
    have h4 : c*|y|^3 ≤ 0.01*(1+(y^2)^2) := by gcongr
    nlinarith [sq_nonneg y]
  calc _ ≤ exp (-2*y^2) * (2*exp (y^2/2)) := by gcongr
    _ = 2*exp (-y^2) * exp (-(1/2)*y^2) := by
        have : exp (-2*y^2) * exp (y^2/2) = exp (-y^2) * exp (-(1/2)*y^2) := by
          rw [← exp_add, ← exp_add]; congr 1; ring
        linear_combination 2*this
    _ ≤ _ := by gcongr

theorem exp_six {x : ℝ} (hx : 0 ≤ x) : x^6/720 ≤ exp x := by
  have h := Real.pow_div_factorial_le_exp x hx 6
  simpa [Nat.factorial] using h

set_option maxHeartbeats 1000000 in
/-- `b(n) = 1 - 2 e^{-π²/2} cos(2π √(n+5/4)) + error`, explicit for large `n = N+1`. -/
theorem main_est {N : ℕ} (hN : 45000 ≤ N) :
    |b (N+1) - (1 - 2*exp (-(π^2/2)) * cos (2*π*√((N:ℝ)+9/4)))| ≤ 0.00056 := by
  have hNr : (45000:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  set r := √((N:ℝ)+9/4) with hrdef
  have hr : 0 < r := by positivity
  have hr2 : r^2 = N+9/4 := sq_sqrt (by positivity)
  have hr212 : 212 ≤ r := by nlinarith
  have hrN : r/N ≤ 0.004717 := by rw [div_le_iff₀ hN0]; nlinarith
  set α := 1/2 - r with hα
  set y : ℤ → ℝ := fun k => (k:ℝ)+α with hy
  set c := √(2/π) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨T, hT, hTs⟩ := p_tail (by omega : 0 < N) hr hr2
  obtain ⟨cs, cb⟩ := cubic α
  have gs : Summable fun k : ℤ => exp (-2*(y k)^2) := by
    have := summ_tilt α 0
    simpa [hy] using this
  set f : ℤ → ℝ := fun k => c * (exp (-2*(y k)^2) - 2*r/N * ((y k)^3 * exp (-2*(y k)^2))) with hf
  have fs : HasSum f (c * (∑' k, exp (-2*(y k)^2) - 2*r/N * ∑' k, (y k)^3 * exp (-2*(y k)^2))) :=
    ((gs.hasSum).sub (cs.hasSum.mul_left _)).mul_left c
  have hpt : ∀ k, ‖p N k - f k‖ ≤ c*(3.301/N) * exp (-(1/2)*(y k)^2) +
      (if ((k:ℝ) + (1/2 - r))^2 ≤ r then 0 else p N k) := by
    intro k
    rw [Real.norm_eq_abs]
    have ef : f k = c * (exp (-2*(y k)^2) * (1 + -(2*r*(y k)^3/N))) := by simp only [hf]; ring
    by_cases h : ((k:ℝ) + (1/2 - r))^2 ≤ r
    · rw [if_pos h, add_zero, ef]
      have hya : -(r-1) ≤ y k := by
        by_contra hh
        have hh := not_le.1 hh
        have : (y k)^2 ≤ r := h
        nlinarith
      have hk1 : (1:ℤ) ≤ k := by
        have : (0:ℝ) < k := by simp only [hy, hα] at hya; linarith
        exact_mod_cast this
      obtain ⟨m, hm⟩ : ∃ m : ℕ, k = emb m := ⟨(k-1).toNat, by rw [emb_apply]; omega⟩
      have ek : (k:ℝ) = (m:ℝ)+1 := by rw [hm, emb_apply]; push_cast; ring
      have t2 : (2:ℝ) * tri (m+1) = (m+1)*(m+1+1) := by exact_mod_cast two_tri (m+1)
      have tp := tri_pos (show 1 ≤ m+1 by omega)
      have hj : ((tri (m+1) - 1 : ℕ):ℝ) = N/2 + (2*r*(y k)+(y k)^2)/2 := by
        rw [Nat.cast_sub tp]
        simp only [hy, hα, ek]
        push_cast
        linear_combination t2/2 + hr2/2
      have := local_limit (by omega : 40000 ≤ N) hr hr2 h hj
      rw [hm, p_emb, ← hm]
      refine this.trans ?_
      rw [← mul_assoc]
      gcongr
      norm_num
    · rw [if_neg h]
      have h := not_le.1 h
      have hp := p_nonneg N k
      have hf1 : |f k| ≤ c*(3.301/N) * exp (-(1/2)*(y k)^2) := by
        have hcc : 2*r/N ≤ 0.01 := by
          have : 2*r/N = 2*(r/N) := by ring
          rw [this]; linarith
        have g := gauss_out (y := y k) (by positivity : 0 ≤ 2*r/N) hcc h
        have e1 : |1 + -(2*r*(y k)^3/N)| ≤ 1 + 2*r/N*|y k|^3 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_one, abs_neg, abs_div, abs_mul, abs_of_pos hN0, abs_of_pos (show 0 < 2*r by positivity), abs_pow]
          apply le_of_eq; ring
        have e2 : 2*exp (-r) ≤ 3.301/N := by
          have h6 := exp_six hr.le
          rw [exp_neg, le_div_iff₀ hN0]
          have : (exp r)⁻¹ ≤ (r^6/720)⁻¹ := by gcongr
          calc 2*(exp r)⁻¹*N ≤ 2*(r^6/720)⁻¹*r^2 := by gcongr; linarith
            _ = 1440/r^4 := by field_simp; norm_num
            _ ≤ 1440/212^4 := by gcongr
            _ ≤ _ := by norm_num
        rw [ef, abs_mul, abs_of_pos hc0, abs_mul, abs_of_pos (exp_pos _), mul_assoc c]
        refine mul_le_mul_of_nonneg_left ?_ hc0.le
        exact (mul_le_mul_of_nonneg_left e1 (exp_pos _).le).trans
          (g.trans (mul_le_mul_of_nonneg_right e2 (exp_pos _).le))
      calc |p N k - f k| ≤ |p N k| + |f k| := abs_sub _ _
        _ ≤ _ := by rw [abs_of_nonneg hp]; linarith
  have hsum := tsum_of_norm_bounded (((summ_half α).hasSum.mul_left (c*(3.301/N))).add hTs) hpt
  rw [((p_sum N).sub fs).tsum_eq, Real.norm_eq_abs] at hsum
  have hhalf := sum_half α
  set G := ∑' k : ℤ, exp (-(1/2) * ((k:ℝ)+α)^2)
  have cc : c * √(2*π) = 2 := by
    rw [hc, ← sqrt_mul (by positivity), show 2/π*(2*π) = 2^2 by field_simp]
    exact sqrt_sq (by norm_num)
  have c79 : c ≤ 0.798 := by
    rw [hc, sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ pi_pos]; nlinarith [pi_gt_d4]
  have b1 : c*(3.301/N)*G ≤ 0.000147 := by
    calc c*(3.301/N)*G ≤ c*(3.301/N)*(√(2*π)*1.001) := by gcongr
      _ = (c*√(2*π))*3.301*1.001/N := by ring
      _ = 6.608602/N := by rw [cc]; norm_num
      _ ≤ 6.608602/45000 := by gcongr
      _ ≤ _ := by norm_num
  have b2 : T ≤ 1e-6 := by
    refine hT.trans ?_
    have h6 := exp_six (show 0 ≤ r/2 by positivity)
    have hs : √((N+1:ℕ):ℝ) ≤ r := by rw [hrdef]; apply sqrt_le_sqrt; push_cast; linarith
    rw [exp_neg]
    calc 2*√((N+1:ℕ):ℝ)*(exp (r/2))⁻¹ ≤ 2*r*((r/2)^6/720)⁻¹ := by gcongr
      _ = 92160/r^5 := by field_simp; norm_num
      _ ≤ 92160/212^5 := by gcongr
      _ ≤ _ := by norm_num
  have b3 : ∃ e, |e| ≤ 2e-8 ∧ c * ∑' k, exp (-2*(y k)^2) = 1 - 2*exp (-(π^2/2))*cos (2*π*r) + e := by
    have hA := pi_half
    have h := poisson (show (0:ℝ) < 2 by norm_num) α 0
    have t := theta_bound (A := π^2/2) (by linarith) (2*π*(α - 0/(2*2)))
    have he := eps_le (A := π^2/2) (by linarith)
    have cs : cos (2*π*(α - 0/(2*2))) = - cos (2*π*r) := by
      rw [← cos_pi_sub]; congr 1; rw [hα]; ring
    rw [cs] at t
    have h2 : c * ∑' k, exp (-2*(y k)^2) = ∑' m : ℤ, exp (-(π^2/2) * (m:ℝ)^2) * cos (2*π*(α - 0/(2*2))*m) := by
      have e : ∑' k, exp (-2*(y k)^2) = ∑' k : ℤ, exp (-2 * ((k:ℝ) + α) ^ 2 + 0 * ((k:ℝ) + α)) := by
        simp only [hy, zero_mul, add_zero]
      rw [e, h, ← mul_assoc, ← mul_assoc]
      have : c * √(π/2) = 1 := by
        rw [hc, ← sqrt_mul (by positivity), show 2/π*(π/2) = 1 by field_simp]; exact sqrt_one
      rw [this]; simp
    rw [h2]
    exact ⟨_, t.trans he, by ring⟩
  obtain ⟨e, he, h3⟩ := b3
  have b4 : |c*(2*r/N * ∑' k, (y k)^3 * exp (-2*(y k)^2))| ≤ 0.000407 := by
    rw [abs_mul, abs_mul, abs_of_pos hc0, abs_of_pos (show 0 < 2*r/N by positivity)]
    calc _ ≤ 0.798*(2*r/N*0.054) := by gcongr
      _ = 0.798*2*0.054*(r/N) := by ring
      _ ≤ 0.798*2*0.054*0.004717 := by gcongr
      _ ≤ _ := by norm_num
  rw [mul_sub, h3] at hsum
  have a1 := abs_le.1 (hsum.trans (add_le_add b1 b2))
  have a2 := abs_le.1 he
  have a3 := abs_le.1 b4
  rw [abs_le]
  norm_num at a1 a2 a3 ⊢
  constructor <;> linarith
end Osc
