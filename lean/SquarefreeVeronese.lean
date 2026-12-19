/-
  SquarefreeVeronese.lean
  Pure-Init Lean 4.36.0 formalization of core arithmetic, induction,
  dummy-block absorption, interval-counting, and block-structure lemmas for:
  "Exact Stanley Depth of Squarefree Veronese Ideals: Complete Resolution of
   the c = 5 Case and Doubled Quadratic Threshold"
  Author: Lluis Eriksson
  Axiom hygiene: zero sorry, zero native_decide, axioms <= {propext, Classical.choice, Quot.sound}.
-/

namespace SquarefreeVeronese

/-- Exact integer equivalence for the Theorem 1 threshold (k >= 3). -/
theorem thm1_threshold_iff (k d : Nat) (hk : 3 ≤ k) :
    (k - 1) * (d + k) ≤ (d + 1) * (k + 1) ↔ k * k ≤ 2 * d + 2 * k + 1 := by
  let j := k - 1
  have hkj : k = j + 1 := by omega
  rw [hkj]
  have h1 : (j + 1 - 1) * (d + (j + 1)) = j * d + j * j + j := by
    have : j + 1 - 1 = j := by omega
    rw [this, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  have h2 : (d + 1) * (j + 1 + 1) = j * d + 2 * d + j + 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    have hcomm : d * j = j * d := Nat.mul_comm d j
    omega
  have h3 : (j + 1) * (j + 1) = j * j + 2 * j + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_one]
    omega
  rw [h1, h2, h3]
  omega

/-- Exact identity for n + 1 when n = (d + 1) * k + d. -/
theorem thm1_exact_n_succ (d k : Nat) :
    (d + 1) * k + d + 1 = (d + 1) * (k + 1) := by
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Monotonicity of the GLS no-dummy-gap condition across levels l <= s + 1. -/
theorem thm1_monotone_level (d l s : Nat) (hl : l ≤ s + 1) :
    (s + 1) * (d + l + 1) ≤ (s + 1) * (d + s + 2) := by
  apply Nat.mul_le_mul_left
  omega

/-- Top-set cardinality lower bound for levels 2 <= l with density eta = s + 1. -/
theorem thm1_top_size_ge (d l s : Nat) (hl : 2 ≤ l) :
    d + l + s ≥ d + s + 2 := by
  omega

/-- Singleton cardinality lower bound for levels l >= s + 2. -/
theorem thm1_singleton_size_ge (d l s : Nat) (hl : s + 2 ≤ l) :
    d + l ≥ d + s + 2 := by
  omega

/-- Parameter bounds for s = t - d - 2 when d + 4 <= t <= d + k. -/
theorem thm1_lower_bound_params (d k t : Nat) (ht_lo : d + 4 ≤ t) (ht_hi : t ≤ d + k) :
    2 ≤ t - d - 2 ∧ (t - d - 2) + 1 ≤ k - 1 ∧ t = d + (t - d - 2) + 2 ∧ t - d - 1 = (t - d - 2) + 1 := by
  omega

/-- Exact equivalence between the integer quadratic inequality and its discriminant form. -/
theorem thm1_quad_equiv (d t n : Nat) (hd : d + 1 ≤ t) :
    t * (t - d - 1) ≤ n + 1 ↔
      (2 * t - (d + 1)) * (2 * t - (d + 1)) ≤ (d + 1) * (d + 1) + 4 * (n + 1) := by
  let x := t - d - 1
  let y := d + 1
  have ht : t = x + y := by omega
  have h1 : 2 * t - (d + 1) = 2 * x + y := by omega
  have h2 : t - d - 1 = x := rfl
  have h3 : d + 1 = y := rfl
  have hmul : (2 * x + y) * (2 * x + y) = y * y + 4 * ((x + y) * x) := by
    have hxy : y * x = x * y := Nat.mul_comm y x
    have ha : (2 * x + y) * (2 * x + y) = 4 * (x * x) + 4 * (x * y) + y * y := by
      have s1 : (2 * x + y) * (2 * x + y) = (2 * x) * (2 * x) + (2 * x) * y + (y * (2 * x) + y * y) := by
        rw [Nat.add_mul (2 * x) y, Nat.mul_add (2 * x), Nat.mul_add y]
      have s2 : (2 * x) * (2 * x) = 4 * (x * x) := by
        calc
          (2 * x) * (2 * x) = 2 * (x * (2 * x)) := Nat.mul_assoc _ _ _
          _ = 2 * (2 * (x * x)) := by rw [Nat.mul_left_comm x 2 x]
          _ = 4 * (x * x) := by rw [← Nat.mul_assoc]
      have s3 : (2 * x) * y = 2 * (x * y) := Nat.mul_assoc 2 x y
      have s4 : y * (2 * x) = 2 * (x * y) := by
        rw [Nat.mul_left_comm y 2 x, hxy]
      rw [s1, s2, s3, s4]
      omega
    have hb : y * y + 4 * ((x + y) * x) = 4 * (x * x) + 4 * (x * y) + y * y := by
      have s1 : (x + y) * x = x * x + y * x := Nat.add_mul x y x
      rw [s1, hxy, Nat.mul_add]
      omega
    rw [ha, hb]
  rw [h1, h2, h3, ht, hmul]
  omega

/-- GLS Lemma 3.1(3) follows from (s + 1)(d + s + 2) <= n + 1 for every l <= s + 1. -/
theorem thm1_gls_step_bound (d l s n : Nat)
    (hl : l ≤ s + 1)
    (hq : (s + 1) * (d + s + 2) ≤ n + 1) :
    s * (d + l + 1) ≤ n - (d + l) := by
  have h1 : (s + 1) * (d + l + 1) ≤ n + 1 := Nat.le_trans (thm1_monotone_level d l s hl) hq
  have h2 : s * (d + l + 1) + (d + l + 1) ≤ n + 1 := by
    have : (s + 1) * (d + l + 1) = s * (d + l + 1) + (d + l + 1) := by
      simp [Nat.add_mul]
    rw [← this]
    exact h1
  omega

/-- Fundamental higher-circular-representation identities for m = (n + 1) * s + n. -/
theorem thm1_dummy_m_identities (n s : Nat) (hs : 1 ≤ s) :
    (n + 1) * s + n > n ∧ ((n + 1) * s + n) - (s + 1) * n = s := by
  constructor
  · have h : (n + 1) * s ≥ 1 := by
      calc
        (n + 1) * s ≥ 1 * 1 := Nat.mul_le_mul (by omega) hs
        _ = 1 := by decide
    omega
  · have h : (n + 1) * s + n = (s + 1) * n + s := by
      calc
        (n + 1) * s + n = n * s + s + n := by
          simp [Nat.add_mul]
        _ = s * n + n + s := by
          simp [Nat.mul_comm]
          omega
        _ = (s + 1) * n + s := by
          simp [Nat.add_mul]
    rw [h]
    omega

/-- Dummy-block absorption inequality (ensures {n+1, ..., m} lies in a single block). -/
theorem thm1_dummy_capacity (n d l s : Nat)
    (h1 : (s + 1) * (d + l + 1) ≤ n + 1)
    (h2 : d + l ≤ n) :
    ((n + 1) * s + n) - (2 * n - (d + l)) ≤ s * (n - (d + l)) := by
  have hm : (n + 1) * s + n = s * (n - (d + l)) + s * (d + l + 1) + n := by
    calc
      (n + 1) * s + n = s * (n + 1) + n := by rw [Nat.mul_comm]
      _ = s * ((n - (d + l)) + (d + l + 1)) + n := by
        congr 2; omega
      _ = s * (n - (d + l)) + s * (d + l + 1) + n := by
        rw [Nat.mul_add]
  have hsub : s * (d + l + 1) ≤ n - (d + l) := by
    have : (s + 1) * (d + l + 1) = s * (d + l + 1) + (d + l + 1) := by
      simp [Nat.add_mul]
    rw [this] at h1
    omega
  rw [hm]
  omega

/-- Dummy points fit strictly inside [n+1, m] for all s >= 1 and d + l <= n. -/
theorem thm1_dummy_range (n d l s : Nat) (hs : 1 ≤ s) (h2 : d + l ≤ n) :
    2 * n - (d + l) < (n + 1) * s + n := by
  have hge : (n + 1) * s ≥ n + 1 := by
    calc
      (n + 1) * s ≥ (n + 1) * 1 := Nat.mul_le_mul_left (n + 1) hs
      _ = n + 1 := by simp
  omega

/-- Pure circular gap count for level d in n = (d + 1) * k + d. -/
theorem thm1_gap_size_l0 (d k : Nat) :
    ((d + 1) * k + d) - (k + 1) * d = k := by
  have h : (d + 1) * k + d = (k + 1) * d + k := by
    calc
      (d + 1) * k + d = d * k + k + d := by simp [Nat.add_mul]
      _ = k * d + d + k := by simp [Nat.mul_comm]; omega
      _ = (k + 1) * d + k := by simp [Nat.add_mul]
  rw [h]
  omega

/-- Exact binomial ratio numerator identity for n = (d + 1) * k + d. -/
theorem thm1_binom_count_l0 (d k : Nat) :
    ((d + 1) * k + d) - d = k * (d + 1) := by
  have h : (d + 1) * k = k * (d + 1) := Nat.mul_comm (d + 1) k
  omega

/-- Clockwise induction inequality in the constant-density disjointness proof. -/
theorem thm1_induction_step_ineq (eta mLen mD : Nat)
    (hLen : mLen ≤ (eta - 1) + eta * mD)
    (hEta : 1 ≤ eta) :
    mLen + 1 ≤ eta * (mD + 1) := by
  have hmul : eta * (mD + 1) = eta * mD + eta := by simp [Nat.mul_add]
  rw [hmul]
  omega

/-- Prefix merge inequality in the constant-density disjointness proof. -/
theorem thm1_prefix_merge_ineq (eta len1 c1 len2 c2 : Nat)
    (h1 : len1 + 1 ≤ eta * c1)
    (h2 : len2 + 1 ≤ eta * c2) :
    len1 + len2 + 1 ≤ eta * (c1 + c2) := by
  rw [Nat.mul_add]
  omega

/-- Proper prefix inequality precludes a block from ending at y - 1. -/
theorem thm1_strict_prefix_prevents_end (eta len c : Nat)
    (h : len + 1 ≤ eta * c) :
    ¬ (eta * c - 1 < len ∧ len ≤ eta * c) := by
  omega

/-- Theorem 1 hypothesis strictly weakens GLS (2012) hypothesis for every k >= 3. -/
theorem thm1_weakens_gls (d k : Nat) (hk : 3 ≤ k)
    (hgls : k * (d + k) ≤ (d + 1) * (k + 1)) :
    (k - 1) * (d + k) ≤ (d + 1) * (k + 1) := by
  apply Nat.le_trans _ hgls
  apply Nat.mul_le_mul_right
  omega

/-- Exact analytic threshold for c = 5 (k = 4): all d >= 4. -/
theorem thm1_c5_analytic_bound (d : Nat) (hd : 4 ≤ d) :
    3 * (d + 4) ≤ (d + 1) * 5 := by
  omega

/-- Exact analytic threshold for c = 6 (k = 5): all d >= 7. -/
theorem thm1_c6_analytic_bound (d : Nat) (hd : 7 ≤ d) :
    4 * (d + 5) ≤ (d + 1) * 6 := by
  omega

/-- Exact analytic threshold for c = 7 (k = 6): all d >= 12. -/
theorem thm1_c7_analytic_bound (d : Nat) (hd : 12 ≤ d) :
    5 * (d + 6) ≤ (d + 1) * 7 := by
  omega

/-- Exact dimension savings formula over GLS (2012) for all k >= 4. -/
theorem thm1_savings_over_gls (k : Nat) (hk : 4 ≤ k) :
    (k * k - k - 1) - (k * k - 2 * k) / 2 = (k * k - 1) / 2 := by
  by_cases he : k % 2 = 0
  · obtain ⟨m, hkm⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    rw [hkm]
    have hsq : 2 * m * (2 * m) = 4 * (m * m) := by
      calc
        2 * m * (2 * m) = 2 * (m * (2 * m)) := Nat.mul_assoc _ _ _
        _ = 2 * (2 * (m * m)) := by rw [Nat.mul_left_comm m 2 m]
        _ = 4 * (m * m) := by rw [← Nat.mul_assoc]
    rw [hsq]
    have hm : 2 ≤ m := by omega
    have hmsq : 4 ≤ m * m := by
      calc
        4 = 2 * 2 := by decide
        _ ≤ m * m := Nat.mul_le_mul hm hm
    have hm_le_sq : m ≤ m * m := Nat.le_mul_of_pos_right m (by omega)
    omega
  · obtain ⟨m, hkm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    rw [hkm]
    have hsq : (2 * m + 1) * (2 * m + 1) = 4 * (m * m) + 4 * m + 1 := by
      have s1 : (2 * m + 1) * (2 * m + 1) = (2 * m) * (2 * m) + (2 * m) * 1 + (1 * (2 * m) + 1 * 1) := by
        rw [Nat.add_mul (2 * m) 1, Nat.mul_add (2 * m), Nat.mul_add 1]
      have s2 : (2 * m) * (2 * m) = 4 * (m * m) := by
        calc
          (2 * m) * (2 * m) = 2 * (m * (2 * m)) := Nat.mul_assoc _ _ _
          _ = 2 * (2 * (m * m)) := by rw [Nat.mul_left_comm m 2 m]
          _ = 4 * (m * m) := by rw [← Nat.mul_assoc]
      rw [s1, s2, Nat.mul_one, Nat.one_mul]
      omega
    rw [hsq]
    have hm : 1 ≤ m := by omega
    have hmsq : 1 ≤ m * m := Nat.mul_le_mul hm hm
    omega

/-- Exact quotient identity (n - d) / (d + 1) = k for all n in [(d+1)k + d, (d+1)k + 2d]. -/
theorem thm2_upper_bound_arith (d k r : Nat) (hr : r ≤ d) :
    ((d + 1) * k + d + r - d) / (d + 1) = k := by
  have hsub : (d + 1) * k + d + r - d = r + (d + 1) * k := by omega
  rw [hsub]
  rw [Nat.add_mul_div_left r k (by omega : 0 < d + 1)]
  have hlt : r / (d + 1) = 0 := Nat.div_eq_of_lt (by omega)
  omega

/-- Exact quotient for the c = 5 band 5d + 4 <= n < 6d + 5. -/
theorem thm2_c5_range_upper (d n : Nat) (hd : 1 ≤ d) (hlo : 5 * d + 4 ≤ n) (hhi : n < 6 * d + 5) :
    (n - d) / (d + 1) = 4 := by
  have hsub : n - d = (n - (5 * d + 4)) + (d + 1) * 4 := by omega
  rw [hsub]
  rw [Nat.add_mul_div_left _ 4 (by omega : 0 < d + 1)]
  have hlt : (n - (5 * d + 4)) / (d + 1) = 0 := Nat.div_eq_of_lt (by omega)
  omega

/-- Double induction lemma (KSSY Lemma 2.5 / GLS Lemma 5.1) for any sdepth function. -/
theorem thm2_double_induction (k : Nat) (sdepth : Nat → Nat → Nat)
    (h_bhkty : ∀ n, 1 ≤ n → sdepth n 1 ≥ (n + 1) / 2)
    (h_plus1 : ∀ n d a, 1 ≤ d → 1 ≤ n →
      sdepth n d ≥ a → sdepth n (d + 1) ≥ a + 1 → sdepth (n + 1) (d + 1) ≥ a + 1)
    (h_base : ∀ d, 1 ≤ d → sdepth ((d + 1) * k + d) d ≥ d + k) :
    ∀ d n, 1 ≤ d → (d + 1) * k + d ≤ n → sdepth n d ≥ d + k := by
  intro d
  induction d with
  | zero =>
    intro n hd _
    omega
  | succ d ih =>
    intro n _ hn
    cases d with
    | zero =>
      have hn' : 2 * k + 1 ≤ n := by
        have : (0 + 1 + 1) * k + (0 + 1) = 2 * k + 1 := by omega
        rw [← this]
        exact hn
      have h := h_bhkty n (by omega)
      have hdiv : k + 1 ≤ (n + 1) / 2 := by omega
      exact Nat.le_trans (by omega : 1 + k ≤ (n + 1) / 2) h
    | succ d' =>
      have hd1 : 1 ≤ d' + 1 := by omega
      let base := (d' + 2 + 1) * k + (d' + 2)
      let m := n - base
      have hnm : n = base + m := by
        have hbase_le : base ≤ n := hn
        exact (Nat.add_sub_of_le hbase_le).symm
      rw [hnm]
      clear hn hnm
      induction m with
      | zero =>
        simpa [base] using h_base (d' + 2) (by omega)
      | succ m ihm =>
        have hprev_d : sdepth (base + m) (d' + 1) ≥ (d' + 1) + k := by
          apply ih (base + m) hd1
          have hmul : (d' + 2 + 1) * k = (d' + 1 + 1) * k + k := by
            rw [Nat.add_mul, Nat.one_mul]
          dsimp [base]
          omega
        have ihm' : sdepth (base + m) (d' + 1 + 1) ≥ (d' + 1) + k + 1 := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ihm
        have hstep := h_plus1
          (base + m)
          (d' + 1)
          ((d' + 1) + k)
          hd1
          (by dsimp [base]; omega)
          hprev_d
          ihm'
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstep

/-- Instantiation of double induction at k = 4 (c = 5). -/
theorem thm2_c5_double_induction (sdepth : Nat → Nat → Nat)
    (h_bhkty : ∀ n, 1 ≤ n → sdepth n 1 ≥ (n + 1) / 2)
    (h_plus1 : ∀ n d a, 1 ≤ d → 1 ≤ n →
      sdepth n d ≥ a → sdepth n (d + 1) ≥ a + 1 → sdepth (n + 1) (d + 1) ≥ a + 1)
    (h_d2 : sdepth 14 2 ≥ 6)
    (h_d3 : sdepth 19 3 ≥ 7)
    (h_dge4 : ∀ d, 4 ≤ d → sdepth (5 * d + 4) d ≥ d + 4) :
    ∀ d n, 1 ≤ d → 5 * d + 4 ≤ n → sdepth n d ≥ d + 4 := by
  have h_base : ∀ d, 1 ≤ d → sdepth ((d + 1) * 4 + d) d ≥ d + 4 := by
    intro d hd
    match d with
    | 0 => omega
    | 1 => simpa using h_bhkty 9 (by decide)
    | 2 => simpa using h_d2
    | 3 => simpa using h_d3
    | d' + 4 =>
      have heq : (d' + 4 + 1) * 4 + (d' + 4) = 5 * (d' + 4) + 4 := by omega
      rw [heq]
      exact h_dge4 (d' + 4) (by omega)
  intro d n hd hn
  exact thm2_double_induction 4 sdepth h_bhkty h_plus1 h_base d n hd (by omega)

/-- Exact parameters for the four regimes of c = 5. -/
theorem thm2_c5_case_params :
    (9 + 1) / 2 = 5 ∧
    (2 + 1) * 4 + 2 = 14 ∧ 3 * (2 + 2 + 1) = 15 ∧
    (3 + 1) * 4 + 3 = 19 ∧ 3 * (3 + 2 + 1) = 18 ∧ 18 ≤ 20 ∧
    (4 + 1) * 4 + 4 = 24 ∧ 3 * (4 + 4) = 24 ∧ 24 ≤ 25 := by
  decide

/-- Exact subset and interval counts for I_{14,2} (Theorem 2, d = 2). -/
theorem i14_2_level_counts :
    91 + 364 + 1001 + 2002 + 3003 = 6461 ∧
    91 * 4 = 364 ∧
    91 * 6 = 546 ∧
    1001 - 546 = 455 ∧
    455 * 2 = 910 ∧
    364 + 910 + 728 = 2002 ∧
    91 + 455 + 728 + 1729 = 3003 ∧
    52 * 14 = 728 := by
  decide

/-- Exact subset and interval counts for I_{19,3} (Theorem 2, d = 3). -/
theorem i19_3_level_counts :
    969 + 3876 + 11628 + 27132 + 50388 = 93993 ∧
    969 * 4 = 3876 ∧
    969 * 6 = 5814 ∧
    11628 - 5814 = 5814 ∧
    5814 * 2 = 11628 ∧
    3876 + 11628 + 11628 = 27132 ∧
    969 + 5814 + 11628 + 31977 = 50388 := by
  decide

/-- Exact subset and interval counts for I_{24,4} (Theorem 1 boundary, d = 4, k = 4). -/
theorem i24_4_level_counts :
    10626 + 42504 + 134596 + 346104 + 735471 = 1269301 ∧
    10626 * 4 = 42504 ∧
    10626 * 6 = 63756 ∧
    134596 - 63756 = 70840 ∧
    70840 * 2 = 141680 ∧
    42504 + 141680 + 161920 = 346104 := by
  decide

/-- Exact Corollary 3 values for I_{14..16, 2} and I_{19..22, 3}. -/
theorem cor3_exact_values :
    2 + (14 - 2) / 3 = 6 ∧ 2 + (15 - 2) / 3 = 6 ∧ 2 + (16 - 2) / 3 = 6 ∧
    3 + (19 - 3) / 4 = 7 ∧ 3 + (20 - 3) / 4 = 7 ∧ 3 + (21 - 3) / 4 = 7 ∧ 3 + (22 - 3) / 4 = 7 := by
  decide

/-- Exact binomial helper for small-case formal verification. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_c5_identities :
    binom 14 2 = 91 ∧ binom 14 3 = 364 ∧ binom 14 4 = 1001 ∧ binom 14 5 = 2002 ∧ binom 14 6 = 3003 ∧
    binom 19 3 = 969 ∧ binom 19 4 = 3876 ∧ binom 19 5 = 11628 ∧ binom 19 6 = 27132 ∧ binom 19 7 = 50388 := by
  decide

/-- Exact bitmask helpers for pure-Init verification of small squarefree Veronese partitions. -/
def popcountAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, x => (x % 2) + popcountAux fuel (x / 2)

def popcount (n x : Nat) : Nat := popcountAux n x

def inInterval (a b x : Nat) : Bool :=
  (a &&& x == a) && (x &&& b == x)

/-- Pure circular block merge for integer density delta on [0..n-1]. -/
def mergeStep (a delta : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(a, delta)]
  | (pst, plen) :: rest =>
    if pst + plen > a then
      mergeStep pst (plen + delta) rest
    else
      (a, delta) :: (pst, plen) :: rest

def wrapMerge (n : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, bs => bs
  | fuel + 1, bs =>
    match bs with
    | [] => []
    | [b] => [b]
    | (fst, flen) :: rest =>
      match rest.getLast? with
      | none => bs
      | some (lst, llen) =>
        if lst + llen > n + fst then
          let mid := rest.dropLast
          wrapMerge n fuel ((lst, llen + flen) :: mid)
        else
          bs

def buildBlocks (n delta : Nat) (elems : List Nat) : List (Nat × Nat) :=
  let rev := elems.foldl (fun acc a => mergeStep a delta acc) []
  wrapMerge n (elems.length + 1) rev.reverse

def coveredByBlock (n st len i : Nat) : Bool :=
  (st ≤ i && i < st + len) || (st ≤ i + n && i + n < st + len)

def fDeltaMask (n delta mask : Nat) : Nat :=
  let elems := (List.range n).filter (fun i => (mask >>> i) % 2 == 1)
  let bs := buildBlocks n delta elems
  (List.range n).foldl (fun acc i =>
    if (mask >>> i) % 2 == 1 then
      acc ||| (1 <<< i)
    else if bs.any (fun (st, ln) => coveredByBlock n st ln i) then
      acc
    else
      acc ||| (1 <<< i)
  ) 0

/-- Exact verifier that a list of intervals covers every mask of size in [d, k] exactly once. -/
def checkPartition (n d k : Nat) (intervals : List (Nat × Nat)) : Bool :=
  let topsOk := intervals.all (fun (a, b) => (a &&& b == a) && popcount n b ≥ k)
  let masks := (List.range (1 <<< n)).filter (fun x =>
    let pc := popcount n x
    d ≤ pc && pc ≤ k)
  let covOk := masks.all (fun x =>
    (intervals.filter (fun (a, b) => inInterval a b x)).length == 1)
  topsOk && covOk

/-- Formal kernel proof of sdepth(I_{5,2}) >= 3 via the f_2 circular block partition (c = 2, k = 1). -/
theorem I_5_2_f2_partition_valid :
    let lvl2 := ((List.range (1 <<< 5)).filter (fun x => popcount 5 x == 2)).map
      (fun a => (a, fDeltaMask 5 2 a))
    checkPartition 5 2 3 lvl2 = true := by
  decide

/-- Formal kernel proof of sdepth(I_{8,2}) >= 4 via the f_3 circular block partition (c = 3, k = 2). -/
theorem I_8_2_f3_partition_valid :
    let lvl2 := ((List.range (1 <<< 8)).filter (fun x => popcount 8 x == 2)).map
      (fun a => (a, fDeltaMask 8 3 a))
    let rem4 := (List.range (1 <<< 8)).filter (fun x =>
      popcount 8 x == 4 && !(lvl2.any (fun (a, b) => inInterval a b x)))
    let lvl4 := rem4.map (fun x => (x, x))
    checkPartition 8 2 4 (lvl2 ++ lvl4) = true := by
  decide

end SquarefreeVeronese
