import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159213_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159213_aux

theorem PEqualNP.Outside.L_meta_159213 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297794057798680576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159213_aux.witness, PEqualNP.Outside.L_meta_159213_aux.basis, by decide, ?_⟩
  decide +kernel
