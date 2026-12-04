import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_314 :
    ∀ (r p : Nat), p ≤ r →
      let indices := Finset.range (r + 2)
      let weightedPower := fun j : Nat => ((r + 1).choose j : Int) * (j : Int) ^ p
      (indices.sum (fun j => (-1 : Int) ^ j * weightedPower j) = 0) ∧
      ((indices.filter (fun j => j % 2 = 0)).sum weightedPower =
        (indices.filter (fun j => j % 2 = 1)).sum weightedPower) := by
  intro r p hp indices weightedPower
  classical
  let w (n j : Nat) : Int := (-1 : Int) ^ j * (n.choose j : Int)
  let S (n : Nat) (f : Nat → Int) : Int := ∑ j ∈ Finset.range (n + 1), w n j * f j
  have step (n : Nat) (f : Nat → Int) : S (n + 1) f = S n (fun j => f j - f (j + 1)) := by
    dsimp only [S]
    rw [Finset.sum_range_succ']
    have h (j : Nat) : w (n + 1) (j + 1) * f (j + 1) =
        w n (j + 1) * f (j + 1) - w n j * f (j + 1) := by
      simp only [w, Nat.choose_succ_succ', Nat.cast_add, pow_succ]
      ring
    simp_rw [h]
    rw [Finset.sum_sub_distrib]
    have hsum : (∑ j ∈ Finset.range (n + 1), w n (j + 1) * f (j + 1)) + w (n + 1) 0 * f 0 =
        ∑ j ∈ Finset.range (n + 1), w n j * f j := by
      have hzero : w n (n + 1) = 0 := by simp [w]
      rw [← show w n 0 = w (n + 1) 0 by simp [w], ← Finset.sum_range_succ' (fun j => w n j * f j),
        Finset.sum_range_succ _ (n + 1), hzero]
      simp
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    linarith only [hsum]
  have lower (x : Int) (d : Nat) : x ^ d - (x + 1) ^ d =
      -(∑ q ∈ Finset.range d, x ^ q * (d.choose q : Int)) := by
    rw [add_pow, Finset.sum_range_succ]
    simp
  have vanish (d : Nat) : ∀ n : Nat, d < n → S n (fun j => (j : Int) ^ d) = 0 := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro n hn
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [step]
      dsimp only [S]
      simp only [Nat.cast_add, Nat.cast_one, lower, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.sum_mul]
      apply neg_eq_zero.mpr
      apply Finset.sum_eq_zero
      intro q hq
      have hq' := Finset.mem_range.mp hq
      change S n (fun j => (j : Int) ^ q) * (d.choose q : Int) = 0
      rw [ih q hq' n (by omega), zero_mul]
  have hs : (indices.sum fun j => (-1 : Int) ^ j * weightedPower j) = 0 := by
    simpa only [indices, weightedPower, S, w, mul_assoc] using vanish p (r + 1) (by omega)
  refine ⟨hs, ?_⟩
  have hParity (j : Nat) : (-1 : Int) ^ j = if j % 2 = 0 then 1 else -1 := by
    have hj : j = j % 2 + 2 * (j / 2) := (Nat.mod_add_div j 2).symm
    conv_lhs => rw [hj, pow_add, pow_mul]
    have hsquare : (-1 : Int) ^ 2 = 1 := by decide
    rw [hsquare, one_pow, mul_one]
    have hm : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hm with hm | hm <;> simp [hm]
  simp_rw [hParity] at hs
  have hsplit (j : Nat) : (if j % 2 = 0 then (1 : Int) else -1) * weightedPower j =
      (if j % 2 = 0 then weightedPower j else 0) - (if j % 2 = 1 then weightedPower j else 0) := by
    have hm : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hm with hm | hm <;> simp [hm]
  simp_rw [hsplit] at hs
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at hs
  exact sub_eq_zero.mp hs
