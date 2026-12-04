import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17127_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [13, 1]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17127_aux

theorem PEqualNP.Outside.L_lib_17127 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4785440416656620 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17127_aux.witness, PEqualNP.Outside.L_lib_17127_aux.basis, by decide, ?_⟩
  decide +kernel
