import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16614_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 14]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16614_aux

theorem PEqualNP.Outside.L_lib_16614 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082215217010289167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16614_aux.witness, PEqualNP.Outside.L_lib_16614_aux.basis, by decide, ?_⟩
  decide +kernel
