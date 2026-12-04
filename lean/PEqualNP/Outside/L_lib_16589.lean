import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16589_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.and, [13, 8]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [12, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16589_aux

theorem PEqualNP.Outside.L_lib_16589 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3098204745131293384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16589_aux.witness, PEqualNP.Outside.L_lib_16589_aux.basis, by decide, ?_⟩
  decide +kernel
