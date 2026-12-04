import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17302_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17302_aux

theorem PEqualNP.Outside.L_lib_17302 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442427394149301043 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17302_aux.witness, PEqualNP.Outside.L_lib_17302_aux.basis, by decide, ?_⟩
  decide +kernel
