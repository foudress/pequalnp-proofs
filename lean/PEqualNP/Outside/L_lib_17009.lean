import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17009_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [15, 11]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17009_aux

theorem PEqualNP.Outside.L_lib_17009 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12303835009458176453 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17009_aux.witness, PEqualNP.Outside.L_lib_17009_aux.basis, by decide, ?_⟩
  decide +kernel
