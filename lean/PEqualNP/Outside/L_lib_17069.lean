import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17069_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17069_aux

theorem PEqualNP.Outside.L_lib_17069 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14753942462603307695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17069_aux.witness, PEqualNP.Outside.L_lib_17069_aux.basis, by decide, ?_⟩
  decide +kernel
