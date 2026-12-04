import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17070_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.and, [12, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [14, 4]⟩,
    ⟨.or, [13, 15]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17070_aux

theorem PEqualNP.Outside.L_lib_17070 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6158495878227642440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_17070_aux.witness, PEqualNP.Outside.L_lib_17070_aux.basis, by decide, ?_⟩
  decide +kernel
