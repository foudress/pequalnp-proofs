import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16732_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16732_aux

theorem PEqualNP.Outside.L_lib_16732 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14762179587275950623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16732_aux.witness, PEqualNP.Outside.L_lib_16732_aux.basis, by decide, ?_⟩
  decide +kernel
