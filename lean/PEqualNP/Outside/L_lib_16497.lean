import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16497_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 12]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16497_aux

theorem PEqualNP.Outside.L_lib_16497 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12360992367011902463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16497_aux.witness, PEqualNP.Outside.L_lib_16497_aux.basis, by decide, ?_⟩
  decide +kernel
