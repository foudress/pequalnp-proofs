import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16412_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [7, 14]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16412_aux

theorem PEqualNP.Outside.L_lib_16412 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17357428135654688989 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16412_aux.witness, PEqualNP.Outside.L_lib_16412_aux.basis, by decide, ?_⟩
  decide +kernel
