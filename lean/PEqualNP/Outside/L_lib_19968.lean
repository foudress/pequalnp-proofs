import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_19968 :
    (∀ u : ZMod 3, (Finset.univ.filter (fun p : ZMod 3 × ZMod 3 => p.1 ≠ u ∧ p.2 ≠ u ∧ p.1 ≠ p.2)).card = 2) ∧
    ((Finset.univ.filter (fun c : Fin 3 → ZMod 3 => ∀ i : Fin 3, c i ≠ c (i + 1))).card = 6) ∧
    (∀ a b c : ZMod 3, (a ≠ b ∧ b ≠ c ∧ c ≠ a) ↔ (a ≠ b ∧ a + b + c = 0)) ∧
    (∀ ma1 ma2 mb1 mb2 : ℤ, 0 ≤ ma1 → 0 ≤ ma2 → 0 ≤ mb1 → 0 ≤ mb2 →
      (ma1 + ma2) * (mb1 + mb2) = (ma1 * mb2 + ma2 * mb1) + (ma1 * mb1 + ma2 * mb2) ∧
      0 ≤ ma1 * mb2 + ma2 * mb1 ∧
      ma1 * mb2 + ma2 * mb1 ≤ (ma1 + ma2) * (mb1 + mb2) ∧
      (ma1 * mb2 + ma2 * mb1 < (ma1 + ma2) * (mb1 + mb2) ↔ (0 < ma1 * mb1 ∨ 0 < ma2 * mb2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro ma1 ma2 mb1 mb2 h0 h1 h2 h3
    have e : (ma1 + ma2) * (mb1 + mb2) = (ma1 * mb2 + ma2 * mb1) + (ma1 * mb1 + ma2 * mb2) := by ring
    have hdiag₁ := mul_nonneg h0 h2
    have hdiag₂ := mul_nonneg h1 h3
    refine ⟨e, by positivity, ?_, ?_⟩
    all_goals rw [e]; omega
