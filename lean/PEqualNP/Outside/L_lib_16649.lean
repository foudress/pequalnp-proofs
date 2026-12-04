import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16649_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [2, 13]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16649_aux

theorem PEqualNP.Outside.L_lib_16649 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17938110582540459519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16649_aux.witness, PEqualNP.Outside.L_lib_16649_aux.basis, by decide, ?_⟩
  decide +kernel
