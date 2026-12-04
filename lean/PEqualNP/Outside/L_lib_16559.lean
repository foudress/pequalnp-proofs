import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16559_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [4, 13]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [16, 9]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16559_aux

theorem PEqualNP.Outside.L_lib_16559 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1736287774467459072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16559_aux.witness, PEqualNP.Outside.L_lib_16559_aux.basis, by decide, ?_⟩
  decide +kernel
