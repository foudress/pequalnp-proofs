import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17089_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17089_aux

theorem PEqualNP.Outside.L_lib_17089 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2169094690760752368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17089_aux.witness, PEqualNP.Outside.L_lib_17089_aux.basis, by decide, ?_⟩
  decide +kernel
