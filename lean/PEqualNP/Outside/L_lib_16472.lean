import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16472_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16472_aux

theorem PEqualNP.Outside.L_lib_16472 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5835715861402099880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16472_aux.witness, PEqualNP.Outside.L_lib_16472_aux.basis, by decide, ?_⟩
  decide +kernel
