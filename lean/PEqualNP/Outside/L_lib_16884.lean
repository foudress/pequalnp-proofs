import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16884_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [11, 5]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [16, 12]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16884_aux

theorem PEqualNP.Outside.L_lib_16884 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18172284119431520509 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16884_aux.witness, PEqualNP.Outside.L_lib_16884_aux.basis, by decide, ?_⟩
  decide +kernel
