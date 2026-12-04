import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16973_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16973_aux

theorem PEqualNP.Outside.L_lib_16973 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927388873313484884 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16973_aux.witness, PEqualNP.Outside.L_lib_16973_aux.basis, by decide, ?_⟩
  decide +kernel
