import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17263_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [11, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17263_aux

theorem PEqualNP.Outside.L_lib_17263 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11577805404814440447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17263_aux.witness, PEqualNP.Outside.L_lib_17263_aux.basis, by decide, ?_⟩
  decide +kernel
