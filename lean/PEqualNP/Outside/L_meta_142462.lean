import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142462_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [8, 6]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142462_aux

theorem PEqualNP.Outside.L_meta_142462 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641735318142976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142462_aux.witness, PEqualNP.Outside.L_meta_142462_aux.basis, by decide, ?_⟩
  decide +kernel
