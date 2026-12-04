import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17083_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17083_aux

theorem PEqualNP.Outside.L_lib_17083 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (912727326837440512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17083_aux.witness, PEqualNP.Outside.L_lib_17083_aux.basis, by decide, ?_⟩
  decide +kernel
