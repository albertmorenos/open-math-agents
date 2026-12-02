import OMAReductions.R_Erdos312_erdos_312_R2

-- Step Erdos312.erdos_312.R2.H1: hypothesis H1 of reduction Erdos312.erdos_312.R2
-- Credit: @albertmorenos
-- Rational-to-real bridge: with c' = log 2 / (2c) and m = ⌊K⌋₊ (so K/2 < m), the rational witness for m
-- gives 2^m (1 - s)^c < 1, which forces 1 - s < exp(-c' K) since 2^m exp(-c' K)^c = exp(log 2 (m - K/2)) ≥ 1.

theorem OMA.solution : OMA.R_Erdos312_erdos_312_R2.H1 := by
  unfold OMA.R_Erdos312_erdos_312_R2.H1
  rintro ⟨c, hc, h⟩
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 / (2 * c), by positivity, ?_⟩
  intro K hK
  have hm1 : 1 ≤ ⌊K⌋₊ := Nat.le_floor (by simpa using hK.le)
  have hmK : (⌊K⌋₊ : ℝ) ≤ K := Nat.floor_le (by linarith)
  have hKm : K < ⌊K⌋₊ + 1 := Nat.lt_floor_add_one K
  have hm1R : (1:ℝ) ≤ ⌊K⌋₊ := by exact_mod_cast hm1
  obtain ⟨N₀, hN⟩ := h ⌊K⌋₊ hm1
  refine ⟨N₀, ?_⟩
  rintro n a ⟨hn, hsum⟩
  have hcast : ∀ T : Finset (Fin n),
      ((∑ i ∈ T, (a i : ℚ)⁻¹ : ℚ) : ℝ) = ∑ i ∈ T, (a i : ℝ)⁻¹ := by
    intro T; push_cast; rfl
  have hq : (⌊K⌋₊ : ℚ) < ∑ i : Fin n, (a i : ℚ)⁻¹ := by
    have h' : ((⌊K⌋₊ : ℚ) : ℝ) < ((∑ i : Fin n, (a i : ℚ)⁻¹ : ℚ) : ℝ) := by
      rw [hcast]; push_cast; linarith
    exact_mod_cast h'
  obtain ⟨S, hS1, hS2⟩ := hN n a hn hq
  have hS1R : (2:ℝ) ^ ⌊K⌋₊ * (1 - ∑ i ∈ S, (a i : ℝ)⁻¹) ^ c < 1 := by
    have h' := (Rat.cast_lt (K := ℝ)).mpr hS1
    rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_pow, Rat.cast_sub, hcast] at h'
    simpa using h'
  have hS2R : ∑ i ∈ S, (a i : ℝ)⁻¹ ≤ 1 := by
    rw [← hcast]; exact_mod_cast hS2
  refine ⟨S, ?_, hS2R⟩
  by_contra hcon
  rw [not_lt] at hcon
  set δ := 1 - ∑ i ∈ S, (a i : ℝ)⁻¹ with hδ
  have hδ' : Real.exp (-(Real.log 2 / (2 * c) * K)) ≤ δ := by rw [hδ]; linarith
  have hpow : Real.exp (-(Real.log 2 / (2 * c) * K)) ^ c ≤ δ ^ c :=
    pow_le_pow_left₀ (Real.exp_pos _).le hδ' c
  have key : (1:ℝ) ≤ (2:ℝ) ^ ⌊K⌋₊ * Real.exp (-(Real.log 2 / (2 * c) * K)) ^ c := by
    rw [← Real.exp_nat_mul, ← Real.exp_log (by norm_num : (0:ℝ) < 2), ← Real.exp_nat_mul,
      ← Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    apply Real.one_le_exp
    have e : (c:ℝ) * -(Real.log 2 / (2 * c) * K) = -(Real.log 2 * K / 2) := by
      field_simp
    rw [e]
    nlinarith
  have h2 : (0:ℝ) ≤ (2:ℝ) ^ ⌊K⌋₊ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hpow h2]
