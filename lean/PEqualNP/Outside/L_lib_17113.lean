import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17113_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.and, [16, 12]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17113_aux

theorem PEqualNP.Outside.L_lib_17113 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18360054200303419649 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17113_aux.witness, PEqualNP.Outside.L_lib_17113_aux.basis, by decide, ?_⟩
  decide +kernel
