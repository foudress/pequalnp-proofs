import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16618_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16618_aux

theorem PEqualNP.Outside.L_lib_16618 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18406431858552588357 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16618_aux.witness, PEqualNP.Outside.L_lib_16618_aux.basis, by decide, ?_⟩
  decide +kernel
