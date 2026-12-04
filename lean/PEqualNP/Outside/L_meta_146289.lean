import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146289_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146289_aux

theorem PEqualNP.Outside.L_meta_146289 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5497853135727513166 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_146289_aux.witness, PEqualNP.Outside.L_meta_146289_aux.basis, by decide, ?_⟩
  decide +kernel
