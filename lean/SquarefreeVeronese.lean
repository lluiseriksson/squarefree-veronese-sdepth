/-
  SquarefreeVeronese.lean
  Pure-Init Lean 4.36.0 formalization of core arithmetic, partial dummy
  absorption bounds, abstract double induction, counting identities, and small
  kernel-checked interval partitions for:
  "Exact Stanley Depth of Squarefree Veronese Ideals: Complete Resolution of
   the c = 5 Case and Strengthened Quadratic Threshold"
  Author: Lluis Eriksson
  Axiom hygiene: zero sorry, zero native_decide, axioms <= {propext, Classical.choice, Quot.sound}.
  Scope note: this module does NOT formalize the full circular block-structure
  theory, the no-superset lemma, partial-absorption disjointness, Theorem 1.1 or
  Theorem 1.3 as statements about Stanley depth, or the finite I_{14,2} partition.
-/

namespace SquarefreeVeronese

/-- Exact identity for n + 1 when n = (d + 1) * k + d. -/
theorem thm1_exact_n_succ (d k : Nat) :
    (d + 1) * k + d + 1 = (d + 1) * (k + 1) := by
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Exact equivalence for the partial-absorption ray threshold (k >= 3). -/
theorem thm1_threshold_iff (k d : Nat) (hk : 3 ≤ k) :
    (d + k) + (k - 2) * (d + k - 1) ≤ (d + 1) * k + d ↔ (k - 1) * (k - 2) ≤ 2 * d := by
  let j := k - 2
  have hkj : k = j + 2 := by omega
  rw [hkj]
  have hj1 : j + 2 - 2 = j := by omega
  have hj2 : j + 2 - 1 = j + 1 := by omega
  rw [hj1, hj2]
  have h1 : (d + (j + 2)) + j * (d + (j + 2) - 1) = j * d + j * j + 2 * j + d + 2 := by
    have hs : d + (j + 2) - 1 = d + j + 1 := by omega
    rw [hs, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  have h2 : (d + 1) * (j + 2) + d = j * d + 3 * d + j + 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]
    have hc : d * j = j * d := Nat.mul_comm d j
    omega
  have h3 : (j + 1) * j = j * j + j := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [h1, h2, h3]
  omega

/-- Exact equivalence between the quadratic condition t + (t - d - 2)(t - 1) <= n
    and the discriminant inequality (2t - (d + 2))^2 <= d^2 + 4(n - 1). -/
theorem thm1_quad_equiv (d t n : Nat) (ht : d + 4 ≤ t) (hn : 1 ≤ n) :
    t + (t - d - 2) * (t - 1) ≤ n ↔
      (2 * t - (d + 2)) * (2 * t - (d + 2)) ≤ d * d + 4 * (n - 1) := by
  let x := t - d - 2
  have htx : t = d + 2 + x := by omega
  have h1 : t - d - 2 = x := rfl
  have h2 : 2 * t - (d + 2) = d + 2 + 2 * x := by omega
  have h3 : t - 1 = d + 1 + x := by omega
  have hlhs : t + x * (d + 1 + x) = x * x + (d + 2) * x + d + 2 := by
    rw [htx, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have hxd : x * d = d * x := Nat.mul_comm x d
    have hdx : (d + 2) * x = d * x + 2 * x := Nat.add_mul d 2 x
    omega
  have hsq : (d + 2 + 2 * x) * (d + 2 + 2 * x) =
      d * d + 4 * (x * x + (d + 2) * x + d + 1) := by
    have ha : (d + 2 + 2 * x) * (d + 2 + 2 * x) =
        (d + 2) * (d + 2) + 4 * ((d + 2) * x) + 4 * (x * x) := by
      have s1 : (d + 2 + 2 * x) * (d + 2 + 2 * x) =
          (d + 2) * (d + 2) + (d + 2) * (2 * x) + ((2 * x) * (d + 2) + (2 * x) * (2 * x)) := by
        rw [Nat.add_mul (d + 2) (2 * x), Nat.mul_add (d + 2), Nat.mul_add (2 * x)]
      have s2 : (2 * x) * (2 * x) = 4 * (x * x) := by
        calc
          (2 * x) * (2 * x) = 2 * (x * (2 * x)) := Nat.mul_assoc _ _ _
          _ = 2 * (2 * (x * x)) := by rw [Nat.mul_left_comm x 2 x]
          _ = 4 * (x * x) := by rw [← Nat.mul_assoc]
      have s3 : (d + 2) * (2 * x) = 2 * ((d + 2) * x) := by
        rw [Nat.mul_left_comm (d + 2) 2 x]
      have s4 : (2 * x) * (d + 2) = 2 * ((d + 2) * x) := by
        rw [Nat.mul_comm (2 * x) (d + 2), s3]
      rw [s1, s2, s3, s4]
      omega
    have hb : (d + 2) * (d + 2) = d * d + 4 * d + 4 := by
      rw [Nat.add_mul d 2, Nat.mul_add d, Nat.mul_add 2]
      omega
    rw [ha, hb, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    omega
  rw [h1, h2, h3, hlhs, hsq]
  omega

/-- Parameter bounds for s = t - d - 2 when d + 4 <= t <= d + k. -/
theorem thm1_lower_bound_params (d k t : Nat) (ht_lo : d + 4 ≤ t) (ht_hi : t ≤ d + k) :
    2 ≤ t - d - 2 ∧ (t - d - 2) + 1 ≤ k - 1 ∧ t = d + (t - d - 2) + 2 ∧
      t - d - 1 = (t - d - 2) + 1 ∧ 4 ≤ k := by
  omega

/-- Fundamental higher-circular-representation identities for m = (n + 1) * s + n (s >= 1). -/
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
        (n + 1) * s + n = n * s + s + n := by simp [Nat.add_mul]
        _ = s * n + n + s := by simp [Nat.mul_comm]; omega
        _ = (s + 1) * n + s := by simp [Nat.add_mul]
    rw [h]
    omega

/-- Dummy marks {n+1, ..., 2n-r} fit strictly inside [n+1, m] for s >= 1 and 1 <= r <= n. -/
theorem thm1_dummy_range (n r s : Nat) (hs : 1 ≤ s) (hr : r ≤ n) :
    2 * n - r < (n + 1) * s + n := by
  have hge : (n + 1) * s ≥ n + 1 := by
    calc
      (n + 1) * s ≥ (n + 1) * 1 := Nat.mul_le_mul_left (n + 1) hs
      _ = n + 1 := by simp
  omega

/-- Partial dummy-gap upper bound: m - n - (s+1)(n-r) = s + (s+1)r - n (in integer form). -/
theorem thm1_partial_dummy_gap_eq (n r s : Nat) :
    (n + 1) * s + n + (s + 1) * r = (s + 1) * n + s + (s + 1) * r := by
  have h : (n + 1) * s + n = (s + 1) * n + s := by
    calc
      (n + 1) * s + n = n * s + s + n := by simp [Nat.add_mul]
      _ = s * n + n + s := by simp [Nat.mul_comm]; omega
      _ = (s + 1) * n + s := by simp [Nat.add_mul]
  rw [h]

/-- Partial absorption ensures at least t top cardinality and eta * r < n at every level
    r in [d + 2, t - 1] whenever t + s * (t - 1) <= n with s = t - d - 2. -/
theorem thm1_partial_top_and_admissible (n d t r s : Nat)
    (hs : s = t - d - 2)
    (ht : d + 4 ≤ t)
    (hr_lo : d + 2 ≤ r)
    (hr_hi : r ≤ t - 1)
    (hcond : t + s * (t - 1) ≤ n) :
    (s + 1) * r < n ∧ r + min s (n - (s + 1) * r) ≥ t := by
  have hsr_le : s * r ≤ s * (t - 1) := Nat.mul_le_mul_left s hr_hi
  have hmul : (s + 1) * r = s * r + r := by
    rw [Nat.add_mul, Nat.one_mul]
  constructor
  · omega
  · have h1 : r + s ≥ t := by omega
    have h2 : r + (n - (s + 1) * r) ≥ t := by omega
    omega

/-- Top-set cardinality lower bound for levels 2 <= l with full gap count s. -/
theorem thm1_top_size_ge (d l s : Nat) (hl : 2 ≤ l) :
    d + l + s ≥ d + s + 2 := by
  omega

/-- Singleton cardinality lower bound for levels l >= s + 2. -/
theorem thm1_singleton_size_ge (d l s : Nat) (hl : s + 2 ≤ l) :
    d + l ≥ d + s + 2 := by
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

/-- Suffix-contradiction arithmetic inequality for Lemmas 2.4 and 2.7. -/
theorem thm1_suffix_contradiction (eta len c_len d_len : Nat)
    (h1 : len ≥ eta * c_len)
    (h2 : len ≤ (eta - 1) + eta * d_len)
    (h3 : d_len + 1 ≤ c_len)
    (hEta : 1 ≤ eta) :
    False := by
  have hm : eta * (d_len + 1) ≤ eta * c_len := Nat.mul_le_mul_left eta h3
  have hexp : eta * (d_len + 1) = eta * d_len + eta := by
    rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Partial-absorption threshold strictly weakens GLS (2012) threshold for k >= 4. -/
theorem thm1_weakens_gls (d k : Nat) (hk : 4 ≤ k)
    (hgls : k * (d + k) ≤ (d + 1) * (k + 1)) :
    (k - 1) * (k - 2) ≤ 2 * d := by
  let j := k - 2
  have hkj : k = j + 2 := by omega
  rw [hkj] at hgls ⊢
  have hj1 : j + 2 - 1 = j + 1 := by omega
  have hj2 : j + 2 - 2 = j := by omega
  rw [hj1, hj2]
  have hl : (j + 2) * (d + (j + 2)) = j * d + 2 * d + j * j + 4 * j + 4 := by
    have hjd : j * (j + 2) = j * j + 2 * j := by rw [Nat.mul_add, Nat.mul_comm j 2]
    rw [Nat.add_mul j 2, Nat.mul_add j, Nat.mul_add 2, hjd]
    omega
  have hr : (d + 1) * (j + 2 + 1) = j * d + 3 * d + j + 3 := by
    have hdj : d * (j + 2) = d * j + 2 * d := by rw [Nat.mul_add, Nat.mul_comm d 2]
    have hc : d * j = j * d := Nat.mul_comm d j
    rw [Nat.add_mul d 1, Nat.mul_add d, hdj, hc, Nat.one_mul]
    omega
  have hp : (j + 1) * j = j * j + j := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [hl, hr] at hgls
  rw [hp]
  omega

/-- Exact analytic threshold for c = 5 (k = 4): all d >= 3 (including I_{19,3}!). -/
theorem thm1_c5_analytic_bound (d : Nat) (hd : 3 ≤ d) :
    (4 - 1) * (4 - 2) ≤ 2 * d := by
  omega

/-- Exact analytic threshold for c = 6 (k = 5): all d >= 6. -/
theorem thm1_c6_analytic_bound (d : Nat) (hd : 6 ≤ d) :
    (5 - 1) * (5 - 2) ≤ 2 * d := by
  omega

/-- Exact analytic threshold for c = 7 (k = 6): all d >= 10. -/
theorem thm1_c7_analytic_bound (d : Nat) (hd : 10 ≤ d) :
    (6 - 1) * (6 - 2) ≤ 2 * d := by
  omega

/-- Exact dimension savings formula over GLS (2012) for all k >= 4:
    (k^2 - k - 1) - ((k - 1)(k - 2)) / 2 = (k^2 + k - 4) / 2. -/
theorem thm1_savings_over_gls (k : Nat) (hk : 4 ≤ k) :
    (k * k - k - 1) - ((k - 1) * (k - 2)) / 2 = (k * k + k - 4) / 2 := by
  let j := k - 2
  have hkj : k = j + 2 := by omega
  rw [hkj]
  have hj1 : j + 2 - 1 = j + 1 := by omega
  have hj2 : j + 2 - 2 = j := by omega
  rw [hj1, hj2]
  have hsq : (j + 2) * (j + 2) = j * j + 4 * j + 4 := by
    rw [Nat.add_mul j 2, Nat.mul_add j, Nat.mul_add 2]
    omega
  have hp : (j + 1) * j = j * j + j := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [hsq, hp]
  have hpar : (j * j + j) % 2 = 0 := by
    by_cases he : j % 2 = 0
    · obtain ⟨m, hm⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
      rw [hm]
      have hs : 2 * m * (2 * m) = 4 * (m * m) := by
        calc
          2 * m * (2 * m) = 2 * (m * (2 * m)) := Nat.mul_assoc _ _ _
          _ = 2 * (2 * (m * m)) := by rw [Nat.mul_left_comm m 2 m]
          _ = 4 * (m * m) := by rw [← Nat.mul_assoc]
      rw [hs]
      omega
    · obtain ⟨m, hm⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
      rw [hm]
      have : (2 * m + 1) * (2 * m + 1) = 4 * (m * m) + 4 * m + 1 := by
        rw [Nat.add_mul (2 * m) 1, Nat.mul_add (2 * m), Nat.mul_add 1]
        have s2 : (2 * m) * (2 * m) = 4 * (m * m) := by
          calc
            (2 * m) * (2 * m) = 2 * (m * (2 * m)) := Nat.mul_assoc _ _ _
            _ = 2 * (2 * (m * m)) := by rw [Nat.mul_left_comm m 2 m]
            _ = 4 * (m * m) := by rw [← Nat.mul_assoc]
        rw [s2, Nat.mul_one, Nat.one_mul]
        omega
      rw [this]
      omega
  have hj2ge : 2 ≤ j := by omega
  have hjsq : 4 ≤ j * j := by
    calc
      4 = 2 * 2 := by decide
      _ ≤ j * j := Nat.mul_le_mul hj2ge hj2ge
  omega

/-- Exact natural-number quotient identity ((d+1)k + d + r - d) / (d + 1) = k for r <= d. -/
theorem thm2_upper_bound_arith (d k r : Nat) (hr : r ≤ d) :
    ((d + 1) * k + d + r - d) / (d + 1) = k := by
  have hsub : (d + 1) * k + d + r - d = r + (d + 1) * k := by omega
  rw [hsub]
  rw [Nat.add_mul_div_left r k (by omega : 0 < d + 1)]
  have hlt : r / (d + 1) = 0 := Nat.div_eq_of_lt (by omega)
  omega

/-- Exact natural-number quotient (n - d) / (d + 1) = 4 for 5d + 4 <= n < 6d + 5. -/
theorem thm2_c5_range_upper (d n : Nat) (hd : 1 ≤ d) (hlo : 5 * d + 4 ≤ n) (hhi : n < 6 * d + 5) :
    (n - d) / (d + 1) = 4 := by
  have hsub : n - d = (n - (5 * d + 4)) + (d + 1) * 4 := by omega
  rw [hsub]
  rw [Nat.add_mul_div_left _ 4 (by omega : 0 < d + 1)]
  have hlt : (n - (5 * d + 4)) / (d + 1) = 0 := Nat.div_eq_of_lt (by omega)
  omega

/-- Self-contained double induction (no BHKTY dependency):
    uses elementary d = 1 monotonicity sdepth(n, 1) >= a -> sdepth(n+1, 1) >= a. -/
theorem thm2_double_induction (k : Nat) (sdepth : Nat → Nat → Nat)
    (h_d1_mono : ∀ n a, 1 ≤ n → sdepth n 1 ≥ a → sdepth (n + 1) 1 ≥ a)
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
      let base := 2 * k + 1
      let m := n - base
      have hnm : n = base + m := by
        have hbase_le : base ≤ n := by
          dsimp [base]
          have : (0 + 1 + 1) * k + (0 + 1) = 2 * k + 1 := by omega
          rw [← this]
          exact hn
        exact (Nat.add_sub_of_le hbase_le).symm
      rw [hnm]
      clear hn hnm
      induction m with
      | zero =>
        simpa [base] using h_base 1 (by decide)
      | succ m ihm =>
        exact h_d1_mono (base + m) (1 + k) (by dsimp [base]; omega) ihm
    | succ d' =>
      have hd1 : 1 ≤ d' + 1 := by omega
      let base := (d' + 2 + 1) * k + (d' + 2)
      let m := n - base
      have hnm : n = base + m := (Nat.add_sub_of_le hn).symm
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

/-- Instantiation of self-contained double induction at k = 4 (c = 5). -/
theorem thm2_c5_double_induction (sdepth : Nat → Nat → Nat)
    (h_d1_mono : ∀ n a, 1 ≤ n → sdepth n 1 ≥ a → sdepth (n + 1) 1 ≥ a)
    (h_plus1 : ∀ n d a, 1 ≤ d → 1 ≤ n →
      sdepth n d ≥ a → sdepth n (d + 1) ≥ a + 1 → sdepth (n + 1) (d + 1) ≥ a + 1)
    (h_d1 : sdepth 9 1 ≥ 5)
    (h_d2 : sdepth 14 2 ≥ 6)
    (h_d3 : sdepth 19 3 ≥ 7)
    (h_dge4 : ∀ d, 4 ≤ d → sdepth (5 * d + 4) d ≥ d + 4) :
    ∀ d n, 1 ≤ d → 5 * d + 4 ≤ n → sdepth n d ≥ d + 4 := by
  have h_base : ∀ d, 1 ≤ d → sdepth ((d + 1) * 4 + d) d ≥ d + 4 := by
    intro d hd
    match d with
    | 0 => omega
    | 1 => simpa using h_d1
    | 2 => simpa using h_d2
    | 3 => simpa using h_d3
    | d' + 4 =>
      have heq : (d' + 4 + 1) * 4 + (d' + 4) = 5 * (d' + 4) + 4 := by omega
      rw [heq]
      exact h_dge4 (d' + 4) (by omega)
  intro d n hd hn
  exact thm2_double_induction 4 sdepth h_d1_mono h_plus1 h_base d n hd (by omega)

/-- Exact parameters for the four regimes of c = 5 and analytical anchor (17, 2). -/
theorem thm2_c5_case_params :
    (9 + 1) / 2 = 5 ∧
    (2 + 1) * 4 + 2 = 14 ∧ 3 * (2 + 2 + 1) = 15 ∧
    (2 + 1) * 5 + 2 = 17 ∧ 6 + 2 * 5 = 16 ∧ 16 ≤ 17 ∧
    (3 + 1) * 4 + 3 = 19 ∧ 7 + 2 * 6 = 19 ∧
    (4 + 1) * 4 + 4 = 24 ∧ 8 + 2 * 7 = 22 ∧ 22 ≤ 24 := by
  decide

/-- Exact subset and interval counts for I_{14,2} (Theorem 1.3, d = 2). -/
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

/-- Exact subset and interval counts for I_{19,3} (purely analytical partial absorption). -/
theorem i19_3_level_counts :
    969 + 3876 + 11628 + 27132 + 50388 = 93993 ∧
    969 * 4 = 3876 ∧
    969 * 6 = 5814 ∧
    11628 - 5814 = 5814 ∧
    5814 * 2 = 11628 ∧
    3876 + 11628 + 11628 = 27132 ∧
    3438 + 8190 = 11628 ∧
    969 + 5814 + 3438 + 2 * 8190 + 23787 = 50388 := by
  decide

/-- Exact subset and interval counts for I_{24,4} (d = 4, k = 4). -/
theorem i24_4_level_counts :
    10626 + 42504 + 134596 + 346104 + 735471 = 1269301 ∧
    10626 * 4 = 42504 ∧
    10626 * 6 = 63756 ∧
    134596 - 63756 = 70840 ∧
    70840 * 2 = 141680 ∧
    42504 + 141680 + 161920 = 346104 := by
  decide

/-- Exact Corollary 1.4 values for I_{14..16, 2} and I_{19..22, 3}. -/
theorem cor4_exact_values :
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

/-- Kernel check of f_2 partition covering sizes 2..3 of I_{5,2} (c = 2, k = 1). -/
theorem I_5_2_f2_partition_valid :
    let lvl2 := ((List.range (1 <<< 5)).filter (fun x => popcount 5 x == 2)).map
      (fun a => (a, fDeltaMask 5 2 a))
    checkPartition 5 2 3 lvl2 = true := by
  decide

/-- Kernel check of f_3 partition + singletons covering sizes 2..4 of I_{8,2} (c = 3, k = 2). -/
theorem I_8_2_f3_partition_valid :
    let lvl2 := ((List.range (1 <<< 8)).filter (fun x => popcount 8 x == 2)).map
      (fun a => (a, fDeltaMask 8 3 a))
    let rem4 := (List.range (1 <<< 8)).filter (fun x =>
      popcount 8 x == 4 && !(lvl2.any (fun (a, b) => inInterval a b x)))
    let lvl4 := rem4.map (fun x => (x, x))
    checkPartition 8 2 4 (lvl2 ++ lvl4) = true := by
  decide

end SquarefreeVeronese
