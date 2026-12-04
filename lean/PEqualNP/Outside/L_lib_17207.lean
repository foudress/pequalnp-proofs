import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17207_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 7]⟩,
    ⟨.and, [15, 4]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17207_aux

theorem PEqualNP.Outside.L_lib_17207 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17568283898562958687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17207_aux.witness, PEqualNP.Outside.L_lib_17207_aux.basis, by decide, ?_⟩
  decide +kernel
