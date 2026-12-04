import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16422_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [13, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16422_aux

theorem PEqualNP.Outside.L_lib_16422 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14614122034604867669 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16422_aux.witness, PEqualNP.Outside.L_lib_16422_aux.basis, by decide, ?_⟩
  decide +kernel
