import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16839_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.or, [15, 8]⟩,
    ⟨.and, [16, 11]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16839_aux

theorem PEqualNP.Outside.L_lib_16839 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374961708906629320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16839_aux.witness, PEqualNP.Outside.L_lib_16839_aux.basis, by decide, ?_⟩
  decide +kernel
