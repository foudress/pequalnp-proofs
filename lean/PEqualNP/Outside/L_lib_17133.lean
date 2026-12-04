import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17133_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [12, 6]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [16, 11]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17133_aux

theorem PEqualNP.Outside.L_lib_17133 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14558636395922168115 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17133_aux.witness, PEqualNP.Outside.L_lib_17133_aux.basis, by decide, ?_⟩
  decide +kernel
