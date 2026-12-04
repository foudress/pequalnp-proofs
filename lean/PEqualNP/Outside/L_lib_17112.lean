import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17112_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [11, 1]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17112_aux

theorem PEqualNP.Outside.L_lib_17112 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1106421826596800650 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17112_aux.witness, PEqualNP.Outside.L_lib_17112_aux.basis, by decide, ?_⟩
  decide +kernel
