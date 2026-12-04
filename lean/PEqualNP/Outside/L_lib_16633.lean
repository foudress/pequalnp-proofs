import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16633_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [11, 0]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16633_aux

theorem PEqualNP.Outside.L_lib_16633 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6151740113997815576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16633_aux.witness, PEqualNP.Outside.L_lib_16633_aux.basis, by decide, ?_⟩
  decide +kernel
