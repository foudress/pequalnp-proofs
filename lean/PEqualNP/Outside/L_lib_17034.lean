import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17034_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [11, 5]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17034_aux

theorem PEqualNP.Outside.L_lib_17034 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14920389692842016831 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17034_aux.witness, PEqualNP.Outside.L_lib_17034_aux.basis, by decide, ?_⟩
  decide +kernel
