import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17012_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.or, [12, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [9, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17012_aux

theorem PEqualNP.Outside.L_lib_17012 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18390447996961686578 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17012_aux.witness, PEqualNP.Outside.L_lib_17012_aux.basis, by decide, ?_⟩
  decide +kernel
