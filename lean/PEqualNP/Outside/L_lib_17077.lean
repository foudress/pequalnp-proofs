import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17077_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.or, [16, 11]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17077_aux

theorem PEqualNP.Outside.L_lib_17077 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18391855721969679701 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17077_aux.witness, PEqualNP.Outside.L_lib_17077_aux.basis, by decide, ?_⟩
  decide +kernel
