import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17038_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17038_aux

theorem PEqualNP.Outside.L_lib_17038 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062524143093467650 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17038_aux.witness, PEqualNP.Outside.L_lib_17038_aux.basis, by decide, ?_⟩
  decide +kernel
