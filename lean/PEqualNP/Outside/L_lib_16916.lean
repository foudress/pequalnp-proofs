import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16916_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [9, 15]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16916_aux

theorem PEqualNP.Outside.L_lib_16916 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8506448678380960496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16916_aux.witness, PEqualNP.Outside.L_lib_16916_aux.basis, by decide, ?_⟩
  decide +kernel
