import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16903_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16903_aux

theorem PEqualNP.Outside.L_lib_16903 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446735866019249049 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16903_aux.witness, PEqualNP.Outside.L_lib_16903_aux.basis, by decide, ?_⟩
  decide +kernel
