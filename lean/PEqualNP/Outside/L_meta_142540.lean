import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142540_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [8, 1]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142540_aux

theorem PEqualNP.Outside.L_meta_142540 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961135462239436 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142540_aux.witness, PEqualNP.Outside.L_meta_142540_aux.basis, by decide, ?_⟩
  decide +kernel
