import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16398_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.or, [16, 10]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16398_aux

theorem PEqualNP.Outside.L_lib_16398 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17721938279167920315 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16398_aux.witness, PEqualNP.Outside.L_lib_16398_aux.basis, by decide, ?_⟩
  decide +kernel
