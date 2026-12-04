import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17004_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.and, [14, 9]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17004_aux

theorem PEqualNP.Outside.L_lib_17004 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15371066936973623296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17004_aux.witness, PEqualNP.Outside.L_lib_17004_aux.basis, by decide, ?_⟩
  decide +kernel
