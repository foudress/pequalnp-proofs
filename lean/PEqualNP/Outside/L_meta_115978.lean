import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_115978_aux

def circuit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [9, 6]⟩], 10⟩

def allowed : GateOp → Bool
  | .and | .or => true
  | .not => true
  | _ => false

theorem legal : FanInTwo circuit := by
  have h : circuit.gates.all
      (fun g => allowed g.op && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have legalGate := List.all_eq_true.mp h g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at legalGate
  refine ⟨?_, legalGate.2⟩
  cases hop : g.op <;> simp [hop, allowed] at legalGate ⊢

end PEqualNP.Outside.L_meta_115978_aux

open PEqualNP.Outside.L_meta_115978_aux in
theorem PEqualNP.Outside.L_meta_115978 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 5 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (313 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨circuit, legal, by decide +kernel, by decide +kernel⟩
