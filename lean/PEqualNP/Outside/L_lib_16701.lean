import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16701_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.and, [15, 14]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16701_aux

theorem PEqualNP.Outside.L_lib_16701 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1962173060915899008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16701_aux.witness, PEqualNP.Outside.L_lib_16701_aux.basis, by decide, ?_⟩
  decide +kernel
