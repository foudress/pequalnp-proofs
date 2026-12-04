import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16652_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [2, 14]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.or, [16, 11]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16652_aux

theorem PEqualNP.Outside.L_lib_16652 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18365489425587327827 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16652_aux.witness, PEqualNP.Outside.L_lib_16652_aux.basis, by decide, ?_⟩
  decide +kernel
