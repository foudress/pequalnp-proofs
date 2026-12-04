import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17068_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [13, 3]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.and, [15, 11]⟩,
    ⟨.and, [12, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17068_aux

theorem PEqualNP.Outside.L_lib_17068 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4611467182315157568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17068_aux.witness, PEqualNP.Outside.L_lib_17068_aux.basis, by decide, ?_⟩
  decide +kernel
