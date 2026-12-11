import Target

open PowerSeries

private theorem coeff_dvd_iff_series (q : ℕ) (A : PowerSeries ℤ) :
    (q : PowerSeries ℤ) ∣ A ↔ ∀ n, (q : ℤ) ∣ coeff n A := by
  constructor
  · rintro ⟨B, rfl⟩ n
    exact ⟨coeff n B, coeff_natCast_mul⟩
  · intro h
    choose b hb using h
    refine ⟨PowerSeries.mk b, ?_⟩
    ext n
    rw [coeff_natCast_mul, coeff_mk, hb n]

private theorem hanna_comp_eq_expand (F : PowerSeries ℤ) (p : ℕ) (hp : p ≠ 0) :
    hanna_comp F (X ^ p) = expand p hp F := by
  ext n
  rw [hanna_comp, coeff_mk]
  simp_rw [← pow_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases h : p ∣ n
  · obtain ⟨j, rfl⟩ := h
    rw [coeff_expand_mul, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Nat.mul_right_inj hp, Ne.symm hij]
    · intro hnot
      have hj : j ≤ p * j := by
        calc
          j = 1 * j := by simp
          _ ≤ p * j := Nat.mul_le_mul_right j (Nat.one_le_iff_ne_zero.mpr hp)
      exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · rw [coeff_expand_of_not_dvd _ _ _ h]
    apply Finset.sum_eq_zero
    intro j _
    have hj : n ≠ p * j := fun he => h ⟨j, he⟩
    simp [hj]

private theorem frobenius_series_base (F : PowerSeries ℤ) (p : ℕ) (hp : p.Prime) :
    (p : PowerSeries ℤ) ∣ F ^ p - hanna_comp F (X ^ p) := by
  let primeFact : Fact p.Prime := ⟨hp⟩
  let red : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hfrob : frobenius (ZMod p) p = RingHom.id (ZMod p) := by
    ext x
    exact ZMod.pow_card x
  have h := map_frobenius_expand (f := PowerSeries.map red F) p hp.ne_zero
  rw [hfrob, PowerSeries.map_id, id_eq] at h
  have hred : PowerSeries.map red (F ^ p - hanna_comp F (X ^ p)) = 0 := by
    rw [hanna_comp_eq_expand F p hp.ne_zero, map_sub, map_pow, map_expand, h, sub_self]
  apply (coeff_dvd_iff_series p _).mpr
  intro n
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  change red (coeff n _) = 0
  rw [← coeff_map, hred, map_zero]

/-- The prime-power congruence in Ma and Zhang's corollary, including the valuation gain. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro F p hp r hr k
  let B : PowerSeries ℤ := hanna_comp F (X ^ p)
  have base : (p : PowerSeries ℤ) ∣ F ^ p - B := frobenius_series_base F p hp
  have hLift (s j : ℕ) : (p : PowerSeries ℤ) ^ (s + 1) ∣
      F ^ (p ^ (s + 1) * j) - B ^ (p ^ s * j) := by
    have h := dvd_sub_pow_of_dvd_sub base s
    rw [← pow_mul F, ← pow_succ' p s] at h
    rw [pow_mul, pow_mul]
    exact h.trans (sub_dvd_pow_sub_pow _ _ j)
  have hCoeff (s j : ℕ) (n : ℕ) :
      (p : ℤ) ^ (s + 1) ∣ coeff n (F ^ (p ^ (s + 1) * j) - B ^ (p ^ s * j)) := by
    have h := hLift s j
    rw [← Nat.cast_pow] at h
    simpa only [Nat.cast_pow] using (coeff_dvd_iff_series (p ^ (s + 1)) _).mp h n
  constructor
  · intro n
    have h : r - 1 + 1 = r := by omega
    simpa only [h] using hCoeff (r - 1) k n
  · intro _ n
    let a := padicValNat p k
    obtain ⟨j, hj⟩ := (pow_padicValNat_dvd : p ^ a ∣ k)
    have hs : r - 1 + a + 1 = r + a := by omega
    have hLeft : p ^ (r + a) * j = p ^ r * k := by
      rw [pow_add, hj, mul_assoc]
    have hRight : p ^ (r - 1 + a) * j = p ^ (r - 1) * k := by
      rw [pow_add, hj, mul_assoc]
    simpa only [hLeft, hRight, hs] using hCoeff (r - 1 + a) j n
