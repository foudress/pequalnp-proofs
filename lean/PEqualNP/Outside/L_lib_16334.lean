import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16334_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16334_aux

theorem PEqualNP.Outside.L_lib_16334 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14972797481599955114 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16334_aux.witness, PEqualNP.Outside.L_lib_16334_aux.basis, by decide, ?_⟩
  decide +kernel
