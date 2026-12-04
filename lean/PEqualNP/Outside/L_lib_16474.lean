import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16474_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.and, [2, 13]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.or, [16, 12]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16474_aux

theorem PEqualNP.Outside.L_lib_16474 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17511099037536726799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16474_aux.witness, PEqualNP.Outside.L_lib_16474_aux.basis, by decide, ?_⟩
  decide +kernel
