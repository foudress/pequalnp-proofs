import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16664_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16664_aux

theorem PEqualNP.Outside.L_lib_16664 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17317748311243165455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16664_aux.witness, PEqualNP.Outside.L_lib_16664_aux.basis, by decide, ?_⟩
  decide +kernel
