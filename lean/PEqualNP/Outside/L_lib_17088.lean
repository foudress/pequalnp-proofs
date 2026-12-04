import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17088_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 12]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17088_aux

theorem PEqualNP.Outside.L_lib_17088 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771526054417794823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17088_aux.witness, PEqualNP.Outside.L_lib_17088_aux.basis, by decide, ?_⟩
  decide +kernel
