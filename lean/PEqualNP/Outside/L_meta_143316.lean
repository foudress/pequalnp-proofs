import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143316_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [6, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143316_aux

theorem PEqualNP.Outside.L_meta_143316 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12105860519009755136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_143316_aux.witness, PEqualNP.Outside.L_meta_143316_aux.basis, by decide, ?_⟩
  decide +kernel
