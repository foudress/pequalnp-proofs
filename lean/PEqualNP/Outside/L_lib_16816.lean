import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16816_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [13, 15]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16816_aux

theorem PEqualNP.Outside.L_lib_16816 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8680820261688899754 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16816_aux.witness, PEqualNP.Outside.L_lib_16816_aux.basis, by decide, ?_⟩
  decide +kernel
