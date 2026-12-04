import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_315 :
    ∀ (n : Nat) (B : ℚ) (sign : Fin n → ℚ) (first second : Fin n → Bool),
      let partialSum := fun (t : Nat) =>
        Finset.univ.sum (fun i : Fin n => if i.val < t then sign i else 0)
      let value := fun (b : Bool) => if b = true then (1 : ℚ) else 0
      (∀ a b : Nat, a ≤ n → b ≤ n → |partialSum a - partialSum b| ≤ B) →
      Monotone first → Monotone second →
        |Finset.univ.sum (fun i => sign i * value (first i))| ≤ B ∧
        |Finset.univ.sum (fun i => sign i * (value (first i) - value (second i)))| ≤ B := by
  intro n B sign first second partialSum value hRange hFirst hSecond
  classical
  have suffix (f : Fin n → Bool) (hf : Monotone f) :
      ∃ t ≤ n, ∀ i : Fin n, f i = true ↔ t ≤ i.val := by
    let P (k : Nat) := k = n ∨ ∃ i : Fin n, i.val = k ∧ f i = true
    have hP : ∃ k, P k := ⟨n, Or.inl rfl⟩
    let t := Nat.find hP
    refine ⟨t, Nat.find_min' hP (Or.inl rfl), fun i => ⟨?_, ?_⟩⟩
    · intro hi
      exact Nat.find_min' hP (Or.inr ⟨i, rfl, hi⟩)
    · intro hi
      rcases Nat.find_spec hP with ht | ⟨j, hj, hj'⟩
      · change t = n at ht
        exact (Nat.not_le_of_lt i.isLt (ht.symm.le.trans hi)).elim
      · change j.val = t at hj
        have hji : j ≤ i := Fin.le_iff_val_le_val.mpr (hj ▸ hi)
        have h := hf hji
        rw [hj'] at h
        cases hfi : f i
        · rw [hfi] at h
          exact ((by decide : ¬ true ≤ false) h).elim
        · rfl
  have sum_suffix (f : Fin n → Bool) (t : Nat)
      (ht : ∀ i : Fin n, f i = true ↔ t ≤ i.val) :
      (∑ i, sign i * value (f i)) = partialSum n - partialSum t := by
    dsimp only [partialSum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [ite_eq_left i.isLt]
    dsimp only [value]
    rw [if_congr (ht i) rfl rfl]
    by_cases h : i.val < t
    · simp [h, Nat.not_le_of_lt h]
    · simp [h, Nat.le_of_not_gt h]
  obtain ⟨a, ha, hAt⟩ := suffix first hFirst
  obtain ⟨b, hb, hBt⟩ := suffix second hSecond
  rw [sum_suffix first a hAt]
  refine ⟨hRange n a le_rfl ha, ?_⟩
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [sum_suffix first a hAt, sum_suffix second b hBt, show
    partialSum n - partialSum a - (partialSum n - partialSum b) = partialSum b - partialSum a by ring]
  exact hRange b a hb ha
