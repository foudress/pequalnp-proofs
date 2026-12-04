import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16877_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [11, 2]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16877_aux

theorem PEqualNP.Outside.L_lib_16877 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14987079045101225461 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16877_aux.witness, PEqualNP.Outside.L_lib_16877_aux.basis, by decide, ?_⟩
  decide +kernel
