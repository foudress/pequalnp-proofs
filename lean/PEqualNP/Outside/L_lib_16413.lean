import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16413_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [11, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16413_aux

theorem PEqualNP.Outside.L_lib_16413 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6506680343176151040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16413_aux.witness, PEqualNP.Outside.L_lib_16413_aux.basis, by decide, ?_⟩
  decide +kernel
