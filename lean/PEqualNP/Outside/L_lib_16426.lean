import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16426_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [3, 14]⟩,
    ⟨.and, [15, 13]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16426_aux

theorem PEqualNP.Outside.L_lib_16426 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152651755108108960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16426_aux.witness, PEqualNP.Outside.L_lib_16426_aux.basis, by decide, ?_⟩
  decide +kernel
