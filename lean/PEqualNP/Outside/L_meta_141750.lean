import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141750_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.not, [8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141750_aux

theorem PEqualNP.Outside.L_meta_141750 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (365072242005 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141750_aux.witness, PEqualNP.Outside.L_meta_141750_aux.basis, by decide, ?_⟩
  decide +kernel
