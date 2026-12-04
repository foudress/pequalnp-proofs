import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16969_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [13, 8]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.and, [1, 15]⟩,
    ⟨.or, [16, 12]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16969_aux

theorem PEqualNP.Outside.L_lib_16969 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9621112738290667456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16969_aux.witness, PEqualNP.Outside.L_lib_16969_aux.basis, by decide, ?_⟩
  decide +kernel
