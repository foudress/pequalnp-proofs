import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16364_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16364_aux

theorem PEqualNP.Outside.L_lib_16364 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14754848749373313027 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16364_aux.witness, PEqualNP.Outside.L_lib_16364_aux.basis, by decide, ?_⟩
  decide +kernel
