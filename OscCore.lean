import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! # OEIS A280352: definitions, the verified finite check, and the binomial tail bound -/

namespace Osc

def tri (k : ℕ) : ℕ := k * (k + 1) / 2
def force {α : Type} (x : ℕ) (f : ℕ → α) : α := match x with | 0 => f 0 | n+1 => f (n+1)
theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by cases x <;> rfl
def walk (N : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, c => c
  | d+1, t, c => force t fun t => force (c * (N - t) / (t + 1)) fun c' => walk N d (t+1) c'
/-- advance the 9 consecutive terms from `N` to `N+1`, then continue -/
def upK (N : ℕ) : ℕ → List ℕ → (List ℕ → Bool) → Bool
  | _, [], f => f []
  | k, c :: l, f => force (c * (N + 1) / (N + 2 - tri k)) fun c' => upK N (k+1) l fun l' => f (c' :: l')
def chk (N _k S : ℕ) : Bool :=
  force (2^N) fun P => force (S*S*(N+1)*1000000) fun Q =>
  Nat.blt (970225*(P*P)) Q &&
  Nat.blt ((S*134217728+P)*(S*134217728+P)*((N+1)*1000000)) (1030225*(P*P)*18014398509481984)
def edge (N k : ℕ) : Bool :=
  Nat.ble 1 k && Nat.ble (tri (k+9)) N && Nat.ble (2*tri (k-1)) (N+2) && Nat.ble (N+2) (2*tri (k+9)) &&
  Nat.ble (40*N) ((N+2-2*tri (k-1))*(N+2-2*tri (k-1))) && Nat.ble (40*N) ((2*tri (k+9)-(N+2))*(2*tri (k+9)-(N+2)))
def shift (N k : ℕ) : Bool := Nat.ble (2*tri k) (N+2) && Nat.ble (40*N) ((N+2-2*tri k)*(N+2-2*tri k))
def loop : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _ => true
  | f+1, N, k, L => force N fun N => force k fun k =>
    match shift N k with
    | true => force (walk N (k+9) (tri (k+8)-1) (L.getLast?.getD 0)) fun c =>
        edge N (k+1) && chk N (k+1) ((L.tail ++ [c]).sum) && upK N (k+1) (L.tail ++ [c]) fun L' => loop f (N+1) (k+1) L'
    | false => edge N k && chk N k L.sum && upK N k L fun L' => loop f (N+1) k L'
def initK (N : ℕ) : ℕ → ℕ → ℕ → (List ℕ → Bool) → Bool
  | 0, _, _, f => f []
  | i+1, k, c, f => initK N i (k+1) (walk N (k+1) (tri k - 1) c) fun l => f (c :: l)
def start (N k f : ℕ) : Bool := force (walk N (tri k - 1) 0 1) fun c => initK N 9 k c fun L => loop f N k L

theorem tri_succ (k : ℕ) : tri (k+1) = tri k + (k+1) := by
  unfold tri
  have : (k+1)*(k+1+1) = k*(k+1) + (k+1)*2 := by ring
  rw [this, Nat.add_mul_div_right _ _ (by norm_num)]
theorem two_tri (k : ℕ) : 2 * tri k = k*(k+1) := by
  unfold tri; exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
theorem tri_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ tri k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [tri_succ]; omega
theorem tri_mono {k m : ℕ} (h : k ≤ m) : tri k ≤ tri m :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem walk_eq (N d t : ℕ) : walk N d t (N.choose t) = N.choose (t+d) := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    have : N.choose t * (N - t) / (t+1) = N.choose (t+1) := by
      rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]
    simp only [walk, force_eq, this, ih]
    congr 1; omega

def W (N : ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | k, m+1 => N.choose (tri k - 1) :: W N (k+1) m

theorem upK_eq (N m k : ℕ) (f : List ℕ → Bool) (hk : 1 ≤ k) (h : tri (k+m) ≤ N) :
    upK N k (W N k m) f = f (W (N+1) k m) := by
  induction m generalizing k f with
  | zero => rfl
  | succ m ih =>
    have h1 : tri k ≤ N := (tri_mono (by omega)).trans h
    have h2 := tri_pos hk
    have : N.choose (tri k - 1) * (N+1) / (N+2-tri k) = (N+1).choose (tri k - 1) := by
      rw [Nat.choose_mul_succ_eq]
      have : N + 1 - (tri k - 1) = N + 2 - tri k := by omega
      rw [this, Nat.mul_div_cancel _ (by omega)]
    simp only [W, upK, force_eq, this]
    rw [ih (k+1) _ (by omega) (by rw [show k+1+m = k+(m+1) by ring]; exact h)]

theorem initK_eq (N m k : ℕ) (f : List ℕ → Bool) (hk : 1 ≤ k) :
    initK N m k (N.choose (tri k - 1)) f = f (W N k m) := by
  induction m generalizing k f with
  | zero => rfl
  | succ m ih =>
    have h2 := tri_pos hk
    have : tri k - 1 + (k+1) = tri (k+1) - 1 := by rw [tri_succ]; omega
    simp only [initK, walk_eq, this, W]
    rw [ih _ _ (by omega)]

def Good (N : ℕ) : Prop := ∃ k, edge N k = true ∧ chk N k (W N k 9).sum = true

theorem loop_good (f : ℕ) : ∀ N k, 1 ≤ k → loop f N k (W N k 9) = true → ∀ i < f, Good (N+i) := by
  induction f with
  | zero => intro _ _ _ _ i hi; omega
  | succ f ih =>
    intro N k hk h i hi
    have fin : ∀ k, 1 ≤ k → (edge N k && chk N k (W N k 9).sum && upK N k (W N k 9) fun L' => loop f (N+1) k L') = true →
        Good (N+i) := by
      intro k hk h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      cases i with
      | zero => exact ⟨k, h1, h2⟩
      | succ i =>
        have h4 : tri (k+9) ≤ N := by
          simp only [edge, Bool.and_eq_true, Nat.ble_eq] at h1; exact h1.1.1.1.1.2
        rw [upK_eq N 9 k _ hk h4] at h3
        have := ih (N+1) k hk h3 i (by omega)
        rwa [show N+1+i = N+(i+1) by ring] at this
    simp only [loop, force_eq] at h
    split at h
    · have e1 : (W N k 9).getLast?.getD 0 = N.choose (tri (k+8) - 1) := by simp [W]
      have h2 := tri_pos (show 1 ≤ k+8 by omega)
      have e2 : tri (k+8) - 1 + (k+9) = tri (k+9) - 1 := by
        have h9 : tri (k+9) = tri (k+8) + (k+9) := tri_succ (k+8)
        omega
      have e3 : (W N k 9).tail ++ [N.choose (tri (k+9) - 1)] = W N (k+1) 9 := by simp [W]
      rw [e1, walk_eq, e2, e3] at h
      exact fin (k+1) (by omega) h
    · exact fin k hk h

theorem start_good {N k f : ℕ} (hk : 1 ≤ k) (h : start N k f = true) : ∀ i < f, Good (N+i) := by
  have h0 : walk N (tri k - 1) 0 1 = N.choose (tri k - 1) := by
    have := walk_eq N (tri k - 1) 0
    simpa using this
  simp only [start, force_eq, h0] at h
  rw [initK_eq _ _ _ _ hk] at h
  exact loop_good f N k hk h

open Real Finset
/-- Hoeffding for the symmetric binomial, one side. -/
theorem tail_one (N : ℕ) (hN : 0 < N) (t : ℝ) (ht : 0 ≤ t) (S : Finset ℕ)
    (hS : ∀ j ∈ S, t ≤ (j:ℝ) - N / 2) :
    ∑ j ∈ S, (N.choose j : ℝ) ≤ 2 ^ N * exp (-2 * t ^ 2 / N) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  set l : ℝ := 4 * t / N with hl
  have hl0 : 0 ≤ l := by positivity
  have h1 : ∑ j ∈ S, (N.choose j : ℝ) ≤
      ∑ j ∈ range (N + 1), (N.choose j : ℝ) * exp (l * ((j:ℝ) - N / 2 - t)) := by
    calc ∑ j ∈ S, (N.choose j : ℝ) = ∑ j ∈ S.filter (· ∈ range (N+1)), (N.choose j : ℝ) := by
          rw [sum_filter]
          refine sum_congr rfl fun j _ => ?_
          split_ifs with h
          · rfl
          · rw [Nat.choose_eq_zero_of_lt (by simpa [Nat.lt_succ_iff] using h)]; simp
      _ ≤ ∑ j ∈ S.filter (· ∈ range (N+1)), (N.choose j : ℝ) * exp (l * ((j:ℝ) - N / 2 - t)) := by
          refine sum_le_sum fun j hj => ?_
          have := hS j (mem_filter.1 hj).1
          exact le_mul_of_one_le_right (by positivity)
            (one_le_exp (mul_nonneg hl0 (by linarith)))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun j hj => (mem_filter.1 hj).2)
            fun _ _ _ => by positivity
  have h2 : ∑ j ∈ range (N + 1), (N.choose j : ℝ) * exp (l * ((j:ℝ) - N / 2 - t)) =
      exp (-(l * t)) * (exp (l/2) + exp (-(l/2))) ^ N := by
    rw [add_pow, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ N := by simpa [Nat.lt_succ_iff] using hj
    rw [← exp_nat_mul, ← exp_nat_mul, Nat.cast_sub hj']
    have : exp (l * ((j:ℝ) - N / 2 - t)) =
        exp (-(l*t)) * (exp ((j:ℝ) * (l/2)) * exp (((N:ℝ) - j) * -(l/2))) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    rw [this]; ring
  have h3 : exp (l/2) + exp (-(l/2)) ≤ 2 * exp (l ^ 2 / 8) := by
    have := cosh_le_exp_half_sq (l/2)
    rw [cosh_eq] at this
    have e : (l/2)^2/2 = l^2/8 := by ring
    rw [e] at this
    linarith
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ exp (-(l * t)) * (2 * exp (l ^ 2 / 8)) ^ N := by gcongr
    _ = 2 ^ N * exp (-2 * t ^ 2 / N) := by
      rw [mul_pow, ← exp_nat_mul]
      have : exp (-2 * t ^ 2 / N) = exp (-(l*t)) * exp (N * (l^2/8)) := by
        rw [← exp_add]; congr 1; rw [hl]; field_simp; ring
      rw [this]; ring

/-- Two-sided version, for a sum along an injective index map. -/
theorem tail_two (N : ℕ) (hN : 0 < N) (t : ℝ) (ht : 0 ≤ t) (K : Finset ℕ) (g : ℕ → ℕ)
    (hg : Set.InjOn g K) (hK : ∀ k ∈ K, t ≤ |(g k:ℝ) - N / 2|) :
    ∑ k ∈ K, (N.choose (g k) : ℝ) ≤ 2 * (2 ^ N * exp (-2 * t ^ 2 / N)) := by
  classical
  rw [← sum_image (f := fun j => (N.choose j : ℝ)) (fun a ha b hb h => hg ha hb h)]
  set S := K.image g
  have hS : ∀ j ∈ S, t ≤ |(j:ℝ) - N/2| := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hj
    exact hK k hk
  rw [← sum_filter_add_sum_filter_not S (fun j : ℕ => (N:ℝ)/2 ≤ (j:ℝ))]
  have h1 := tail_one N hN t ht (S.filter (fun j : ℕ => (N:ℝ)/2 ≤ (j:ℝ))) (by
    intro j hj
    obtain ⟨a, b⟩ := mem_filter.1 hj
    have := hS j a
    rwa [abs_of_nonneg (by linarith)] at this)
  have h2 : ∑ j ∈ S.filter (fun j : ℕ => ¬ (N:ℝ)/2 ≤ (j:ℝ)), (N.choose j : ℝ) ≤ 2 ^ N * exp (-2 * t ^ 2 / N) := by
    have hle : ∀ j ∈ S.filter (fun j : ℕ => ¬ (N:ℝ)/2 ≤ (j:ℝ)), j ≤ N := by
      intro j hj
      have h := not_le.1 (mem_filter.1 hj).2
      have : (0:ℝ) ≤ N := by positivity
      exact_mod_cast (by linarith : (j:ℝ) ≤ N)
    have e : ∑ j ∈ S.filter (fun j : ℕ => ¬ (N:ℝ)/2 ≤ (j:ℝ)), (N.choose j : ℝ) =
        ∑ j ∈ (S.filter (fun j : ℕ => ¬ (N:ℝ)/2 ≤ (j:ℝ))).image (fun j => N - j), (N.choose j : ℝ) := by
      rw [sum_image]
      · exact sum_congr rfl fun j hj => by rw [Nat.choose_symm (hle j hj)]
      · intro a ha b hb h
        have := hle a ha; have := hle b hb
        simp only at h
        omega
    rw [e]
    refine tail_one N hN t ht _ ?_
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
    have := hS i (mem_filter.1 hi).1
    have h := not_le.1 (mem_filter.1 hi).2
    rw [abs_of_neg (by linarith)] at this
    rw [Nat.cast_sub (hle i hi)]
    linarith
  linarith
/-- A280352(n), by Borysowicz's formula. -/
def a (n : ℕ) : ℕ := ∑ k ∈ range n, (n-1).choose (tri (k+1) - 1)
/-- The normalised sequence. -/
noncomputable def b (n : ℕ) : ℝ := a n * √n / 2^(n-1)

theorem idx_inj : Function.Injective fun k => tri (k+1) - 1 := by
  apply StrictMono.injective
  apply strictMono_nat_of_lt_succ
  intro k
  have h : tri (k+1+1) = tri (k+1) + (k+1+1) := tri_succ (k+1)
  have := tri_pos (show 1 ≤ k+1 by omega)
  show tri (k+1) - 1 < tri (k+1+1) - 1
  omega

set_option maxHeartbeats 1000000 in
theorem good_bound {N : ℕ} (hN : 0 < N) (h : Good N) : |b (N+1) - 1| < 0.015 := by
  obtain ⟨k0, he, hc⟩ := h
  simp only [edge, Bool.and_eq_true, Nat.ble_eq] at he
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := he
  simp only [chk, force_eq, Bool.and_eq_true, Nat.blt_eq] at hc
  obtain ⟨c1, c2⟩ := hc
  set S := (W N k0 9).sum with hS
  have hk9 : k0 + 9 ≤ tri (k0+9) := by
    have := two_tri (k0+9)
    nlinarith
  set K := range (N+1)
  set K1 := K.filter fun k => k0 ≤ k+1 ∧ k+1 < k0+9
  have e1 : ∑ k ∈ K1, N.choose (tri (k+1) - 1) = S := by
    have : K1 = (range 9).image fun i => k0 - 1 + i := by
      ext k
      simp only [K1, K, mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨_, _, _⟩; exact ⟨k+1-k0, by omega, by omega⟩
      · rintro ⟨i, _, rfl⟩; omega
    rw [this, sum_image (by intro x _ y _ h; simp only at h; omega), hS]
    have e : ∀ i, k0 - 1 + i + 1 = k0 + i := fun i => by omega
    simp only [e]
    simp [sum_range_succ, W]
    ring
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have e2 : ∑ k ∈ K.filter (fun k => ¬ (k0 ≤ k+1 ∧ k+1 < k0+9)), (N.choose (tri (k+1) - 1) : ℝ) ≤ 2^N / 2^27 := by
    refine (tail_two N hN (√(10*N)) (by positivity) _ (fun k => tri (k+1) - 1) (idx_inj.injOn) ?_).trans ?_
    · intro k hk
      have hk' := (mem_filter.1 hk).2
      have tp := tri_pos (show 1 ≤ k+1 by omega)
      have hsq : (40:ℝ)*N ≤ (2*((tri (k+1) - 1 : ℕ):ℝ) - N)^2 := by
        rw [Nat.cast_sub tp]
        by_cases hl : k+1 < k0
        · have hm := tri_mono (show k+1 ≤ k0-1 by omega)
          have h5' : (40:ℝ)*N ≤ ((N:ℝ)+2-2*tri (k0-1))*((N:ℝ)+2-2*tri (k0-1)) := by
            have := (Nat.cast_le (α := ℝ)).2 h5
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h3] at this
            push_cast at this; exact this
          have h3' : (2:ℝ)*tri (k0-1) ≤ N+2 := by exact_mod_cast h3
          have hm' : (tri (k+1):ℝ) ≤ tri (k0-1) := by exact_mod_cast hm
          push_cast
          nlinarith
        · have hm := tri_mono (show k0+9 ≤ k+1 by omega)
          have h6' : (40:ℝ)*N ≤ (2*tri (k0+9)-((N:ℝ)+2))*(2*tri (k0+9)-((N:ℝ)+2)) := by
            have := (Nat.cast_le (α := ℝ)).2 h6
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h4] at this
            push_cast at this; exact this
          have h4' : (N:ℝ)+2 ≤ 2*tri (k0+9) := by exact_mod_cast h4
          have hm' : (tri (k0+9):ℝ) ≤ tri (k+1) := by exact_mod_cast hm
          push_cast
          nlinarith
      show √(10*(N:ℝ)) ≤ |((tri (k+1) - 1 : ℕ):ℝ) - N/2|
      refine Real.sqrt_le_iff.2 ⟨abs_nonneg _, ?_⟩
      rw [sq_abs]
      have e : (((tri (k+1) - 1 : ℕ):ℝ) - N/2)^2 = (2*((tri (k+1) - 1 : ℕ):ℝ) - N)^2/4 := by ring
      rw [e]; linarith
    · rw [sq_sqrt (by positivity)]
      have : -2*(10*(N:ℝ))/N = -20 := by field_simp; norm_num
      rw [this, exp_neg]
      have he : (2:ℝ)^28 ≤ exp 20 := by
        have := exp_one_gt_d9
        have e : exp 20 = exp 1 ^ 20 := by rw [← exp_nat_mul]; norm_num
        rw [e]
        calc (2:ℝ)^28 ≤ 2.7^20 := by norm_num
          _ ≤ _ := by gcongr; linarith
      have : (exp 20)⁻¹ ≤ ((2:ℝ)^28)⁻¹ := by gcongr
      have hp : (0:ℝ) < 2^N := by positivity
      calc 2 * ((2:ℝ)^N * (exp 20)⁻¹) ≤ 2 * ((2:ℝ)^N * ((2:ℝ)^28)⁻¹) := by gcongr
        _ = _ := by ring
  have e3 : (a (N+1) : ℝ) = S + ∑ k ∈ K.filter (fun k => ¬ (k0 ≤ k+1 ∧ k+1 < k0+9)), (N.choose (tri (k+1) - 1) : ℝ) := by
    rw [← e1]
    push_cast
    rw [sum_filter_add_sum_filter_not]
    simp [a, K]
  have e4 : (0:ℝ) ≤ ∑ k ∈ K.filter (fun k => ¬ (k0 ≤ k+1 ∧ k+1 < k0+9)), (N.choose (tri (k+1) - 1) : ℝ) :=
    sum_nonneg fun _ _ => by positivity
  set A : ℝ := (a (N+1) : ℝ)
  set r := √((N+1 : ℕ):ℝ) with hr
  have hr0 : 0 < r := by positivity
  have hr2 : r^2 = N+1 := by rw [hr, sq_sqrt (by positivity)]; push_cast; ring
  set P : ℝ := 2^N with hP
  have hP0 : 0 < P := by positivity
  have c1' : 970225*(P*P) < S*S*((N:ℝ)+1)*1000000 := by rw [hP]; exact_mod_cast c1
  have c2' : ((S:ℝ)*134217728+P)*(S*134217728+P)*(((N:ℝ)+1)*1000000) < 1030225*(P*P)*18014398509481984 := by
    rw [hP]; exact_mod_cast c2
  rw [← hr2] at c1' c2'
  have hS0 : (0:ℝ) ≤ S := by positivity
  have d1 : 0.985*P < S*r := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    nlinarith
  have d2 : (S*134217728+P)*r < 1.015*P*134217728 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    nlinarith
  have hb : b (N+1) = A*r/P := by simp [b, A, r, P]
  have u1 : S*r ≤ A*r := by gcongr; linarith
  have u2 : A*r ≤ (S+P/2^27)*r := by gcongr; linarith
  have u3 : (S+P/2^27)*r < 1.015*P := by
    have : (S+P/2^27)*r = (S*134217728+P)*r/134217728 := by ring
    rw [this, div_lt_iff₀ (by norm_num)]; exact d2
  rw [hb, abs_lt]
  constructor
  · have : 0.985 < A*r/P := by rw [lt_div_iff₀ hP0]; linarith
    linarith
  · have : A*r/P < 1.015 := by rw [div_lt_iff₀ hP0]; linarith
    linarith
end Osc
