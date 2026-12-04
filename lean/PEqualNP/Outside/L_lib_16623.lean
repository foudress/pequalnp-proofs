import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16623_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16623_aux

theorem PEqualNP.Outside.L_lib_16623 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872348223608942796 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16623_aux.witness, PEqualNP.Outside.L_lib_16623_aux.basis, by decide, ?_⟩
  decide +kernel
