import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16712_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16712_aux

theorem PEqualNP.Outside.L_lib_16712 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10055408754604178432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16712_aux.witness, PEqualNP.Outside.L_lib_16712_aux.basis, by decide, ?_⟩
  decide +kernel
