import Target

theorem e2b4b_cyc (d : ℕ) (hd : 0 < d) :
    0 < (Polynomial.cyclotomic d ℤ).eval 2 ∧
      (Polynomial.cyclotomic d ℤ).eval 2 ≤ 3 ^ Nat.totient d := by
  refine ⟨Polynomial.cyclotomic_pos' d (by norm_num), ?_⟩
  rcases (by omega : d = 1 ∨ d = 2 ∨ 3 ≤ d) with rfl | rfl | h3
  · simp
  · simp [Polynomial.cyclotomic_two]
  · have hR := Polynomial.cyclotomic_eval_lt_add_one_pow_totient h3 (q := (2 : ℝ)) (by norm_num)
    have hc : (((Polynomial.cyclotomic d ℤ).eval 2 : ℤ) : ℝ) =
        (Polynomial.cyclotomic d ℝ).eval 2 := by
      have := Polynomial.cyclotomic.eval_apply (2 : ℤ) d (Int.castRingHom ℝ)
      simpa using this.symm
    have h : (((Polynomial.cyclotomic d ℤ).eval 2 : ℤ) : ℝ) < (3 : ℝ) ^ Nat.totient d := by
      rw [hc]; norm_num at hR ⊢; exact hR
    exact_mod_cast h.le

theorem e2b4b_fac (K : ℕ) (hK : 0 < K) (p : ℕ) (hp : p.Prime) (hdvd : p ∣ 2 ^ K - 1) :
    p ≤ 3 ^ Nat.totient K := by
  have hprod : ((2 ^ K - 1 : ℕ) : ℤ) =
      ∏ d ∈ K.divisors, (Polynomial.cyclotomic d ℤ).eval 2 := by
    rw [← Polynomial.eval_prod, Polynomial.prod_cyclotomic_eq_X_pow_sub_one hK]
    simp [Nat.cast_sub Nat.one_le_two_pow]
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdz : (p : ℤ) ∣ ∏ d ∈ K.divisors, (Polynomial.cyclotomic d ℤ).eval 2 := by
    rw [← hprod]; exact Int.natCast_dvd_natCast.mpr hdvd
  obtain ⟨d, hd, hpd⟩ := (Prime.dvd_finsetProd_iff hpz _).mp hdz
  have hdK : d ∣ K := Nat.dvd_of_mem_divisors hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  obtain ⟨hpos, hle⟩ := e2b4b_cyc d hd0
  have h1 : (p : ℤ) ≤ (Polynomial.cyclotomic d ℤ).eval 2 := Int.le_of_dvd hpos hpd
  have h2 : Nat.totient d ≤ Nat.totient K :=
    Nat.le_of_dvd (Nat.totient_pos.mpr hK) (Nat.totient_dvd_of_dvd hdK)
  have h3 : (3 : ℤ) ^ Nat.totient d ≤ 3 ^ Nat.totient K := pow_le_pow_right₀ (by norm_num) h2
  have h4 : (p : ℤ) ≤ ((3 ^ Nat.totient K : ℕ) : ℤ) := by push_cast; linarith
  exact_mod_cast h4

theorem e2b4b_maxA (K : ℕ) (hK : 2 ≤ K) : (2 ^ K - 1).maxPrimeFac ≤ 3 ^ Nat.totient K := by
  have h4 : 4 ≤ 2 ^ K := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have h1 : 1 < 2 ^ K - 1 := by omega
  exact e2b4b_fac K (by omega) _ (Nat.prime_maxPrimeFac_of_one_lt h1) Nat.maxPrimeFac_dvd

theorem e2b4b_maxB (K : ℕ) (hK : 1 ≤ K) : (2 ^ K).maxPrimeFac = 2 := by
  have h1 : 1 < 2 ^ K := Nat.one_lt_two_pow (by omega)
  have hp := Nat.prime_maxPrimeFac_of_one_lt h1
  have hd : (2 ^ K).maxPrimeFac ∣ 2 ^ K := Nat.maxPrimeFac_dvd
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)

theorem e2b4b_small (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 2 ∣ K ∧ 0 < K ∧ (Nat.totient K : ℝ) < ε * K := by
  obtain ⟨M, hM⟩ : ∃ M, -Real.log ε < ∑ i ∈ Finset.range M,
      Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i := by
    by_contra h
    simp only [not_exists, not_lt] at h
    exact not_summable_one_div_on_primes (summable_of_sum_range_le
      (fun n => Set.indicator_nonneg (fun k _ => by positivity) n) h)
  set S := (Finset.range (max M 3)).filter Nat.Prime with hS
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have h2S : 2 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have hKpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hSp p hp).pos
  refine ⟨∏ p ∈ S, p, Finset.dvd_prod_of_mem _ h2S, hKpos, ?_⟩
  have hK0 : (0 : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) := by exact_mod_cast hKpos
  have hpf : (∏ p ∈ S, p).primeFactors = S := Nat.primeFactors_prod hSp
  have hq := Nat.totient_eq_mul_prod_factors (∏ p ∈ S, p)
  rw [hpf] at hq
  have hr : (Nat.totient (∏ p ∈ S, p) : ℝ) =
      ((∏ p ∈ S, p : ℕ) : ℝ) * ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hq
    push_cast at this ⊢
    exact this
  have hsum : -Real.log ε < ∑ p ∈ S, (p : ℝ)⁻¹ := by
    calc -Real.log ε < _ := hM
      _ ≤ ∑ i ∈ Finset.range (max M 3),
          Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.mpr (le_max_left _ _))
            (fun i _ _ => Set.indicator_nonneg (fun k _ => by positivity) i)
      _ = ∑ p ∈ S, (p : ℝ)⁻¹ := by
          rw [hS, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro i _
          simp [Set.indicator_apply]
  have hprod : ∏ p ∈ S, (1 - (p : ℝ)⁻¹) < ε := by
    calc ∏ p ∈ S, (1 - (p : ℝ)⁻¹) ≤ ∏ p ∈ S, Real.exp (-(p : ℝ)⁻¹) := by
          apply Finset.prod_le_prod₀
          · intro p hp
            have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (hSp p hp).one_lt.le
            have h2 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
            linarith
          · intro p _
            have := Real.add_one_le_exp (-(p : ℝ)⁻¹)
            linarith
      _ = Real.exp (-∑ p ∈ S, (p : ℝ)⁻¹) := by
          rw [← Finset.sum_neg_distrib, Real.exp_sum]
      _ < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr (by linarith)
      _ = ε := Real.exp_log hε
  rw [hr]
  calc ((∏ p ∈ S, p : ℕ) : ℝ) * ∏ p ∈ S, (1 - (p : ℝ)⁻¹)
      < ((∏ p ∈ S, p : ℕ) : ℝ) * ε := mul_lt_mul_of_pos_left hprod hK0
    _ = ε * ((∏ p ∈ S, p : ℕ) : ℝ) := mul_comm _ _

theorem e2b4b_tot (K j : ℕ) (h2 : 2 ∣ K) :
    Nat.totient (K * 2 ^ j) = Nat.totient K * 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hd : 2 ∣ K * 2 ^ j := Dvd.dvd.mul_right h2 _
    rw [show K * 2 ^ (j + 1) = 2 * (K * 2 ^ j) by ring,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two hd, ih]
    ring

theorem e2b4b_low (K : ℕ) (hK : 1 ≤ K) (c : ℝ) (hc : 0 ≤ c) :
    (2 : ℝ) ^ (((K - 1 : ℕ) : ℝ) * c) ≤ ((2 ^ K - 1 : ℕ) : ℝ) ^ c := by
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  apply Real.rpow_le_rpow (by positivity) _ hc
  have hpow : 2 ^ K = 2 * 2 ^ (K - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h1 : 1 ≤ 2 ^ (K - 1) := Nat.one_le_two_pow
  have h : 2 ^ (K - 1) ≤ 2 ^ K - 1 := by omega
  exact_mod_cast h

theorem wishpool_solution : wishpool_target_prop := by
  intro a b ha hb N
  obtain ⟨K, h2K, hK0, hKφ⟩ := e2b4b_small (a / 4) (by positivity)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (N : ℝ) + 3 + 1 / b < 2 ^ j :=
    pow_unbounded_of_one_lt _ (by norm_num)
  have hge : 2 ^ j ≤ K * 2 ^ j := Nat.le_mul_of_pos_left _ hK0
  have hgeR : (2 : ℝ) ^ j ≤ ((K * 2 ^ j : ℕ) : ℝ) := by exact_mod_cast hge
  have hb' : 0 < 1 / b := by positivity
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set L := K * 2 ^ j with hL
  have hLR : (N : ℝ) + 3 + 1 / b < L := lt_of_lt_of_le hj hgeR
  have hL2 : 2 ≤ L := by
    have : (2 : ℝ) < L := by linarith
    exact_mod_cast this.le
  have hNL : N < L := by
    have : (N : ℝ) < L := by linarith
    exact_mod_cast this
  have hφ : (Nat.totient L : ℝ) < a / 4 * L := by
    rw [hL, e2b4b_tot K j h2K]
    push_cast
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    calc (Nat.totient K : ℝ) * 2 ^ j < a / 4 * K * 2 ^ j := mul_lt_mul_of_pos_right hKφ h2j
      _ = a / 4 * (K * 2 ^ j) := by ring
  have hL1R : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  refine ⟨2 ^ L - 1, ?_, ?_, ?_, ?_⟩
  · have h4 : 4 ≤ 2 ^ L := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL2
    omega
  · have : L < 2 ^ L := Nat.lt_two_pow_self
    omega
  · have hA : ((2 ^ L - 1).maxPrimeFac : ℝ) ≤ (3 : ℝ) ^ Nat.totient L := by
      exact_mod_cast e2b4b_maxA L hL2
    have h34 : (3 : ℝ) ^ Nat.totient L ≤ (2 : ℝ) ^ (((2 * Nat.totient L : ℕ) : ℝ)) := by
      rw [Real.rpow_natCast, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hlt : (2 : ℝ) ^ (((2 * Nat.totient L : ℕ) : ℝ)) < (2 : ℝ) ^ (((L - 1 : ℕ) : ℝ) * a) := by
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      rw [hL1R]
      push_cast
      nlinarith
    exact lt_of_le_of_lt hA (lt_of_le_of_lt h34 (lt_of_lt_of_le hlt (e2b4b_low L (by omega) a ha.le)))
  · have hn1 : 2 ^ L - 1 + 1 = 2 ^ L := Nat.sub_add_cancel Nat.one_le_two_pow
    rw [hn1, e2b4b_maxB L (by omega)]
    have hlt : (2 : ℝ) ^ (1 : ℝ) < (2 : ℝ) ^ (((L - 1 : ℕ) : ℝ) * b) := by
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      rw [hL1R]
      have h1 : 1 / b + 2 < (L : ℝ) := by linarith
      have h2 : (1 / b) * b = 1 := by field_simp
      nlinarith
    rw [Real.rpow_one] at hlt
    exact_mod_cast lt_of_lt_of_le hlt (e2b4b_low L (by omega) b hb.le)
