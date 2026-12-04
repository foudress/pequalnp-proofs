import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17212_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 0]⟩,
    ⟨.or, [13, 6]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [16, 12]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17212_aux

theorem PEqualNP.Outside.L_lib_17212 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14594735561997155225 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17212_aux.witness, PEqualNP.Outside.L_lib_17212_aux.basis, by decide, ?_⟩
  decide +kernel
