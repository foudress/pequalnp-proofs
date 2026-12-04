import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17284_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [12, 6]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17284_aux

theorem PEqualNP.Outside.L_lib_17284 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (287952217073912320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17284_aux.witness, PEqualNP.Outside.L_lib_17284_aux.basis, by decide, ?_⟩
  decide +kernel
