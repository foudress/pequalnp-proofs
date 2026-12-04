import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16892_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16892_aux

theorem PEqualNP.Outside.L_lib_16892 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361077499047419925 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16892_aux.witness, PEqualNP.Outside.L_lib_16892_aux.basis, by decide, ?_⟩
  decide +kernel
