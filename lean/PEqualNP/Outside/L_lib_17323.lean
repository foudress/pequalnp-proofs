import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17323_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [3, 14]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17323_aux

theorem PEqualNP.Outside.L_lib_17323 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9804223202931498335 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17323_aux.witness, PEqualNP.Outside.L_lib_17323_aux.basis, by decide, ?_⟩
  decide +kernel
