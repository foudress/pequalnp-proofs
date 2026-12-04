import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16644_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [15, 2]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16644_aux

theorem PEqualNP.Outside.L_lib_16644 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17906311566395928688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16644_aux.witness, PEqualNP.Outside.L_lib_16644_aux.basis, by decide, ?_⟩
  decide +kernel
