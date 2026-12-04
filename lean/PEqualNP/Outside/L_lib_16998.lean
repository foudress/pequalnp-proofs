import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16998_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16998_aux

theorem PEqualNP.Outside.L_lib_16998 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8589343299544021552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16998_aux.witness, PEqualNP.Outside.L_lib_16998_aux.basis, by decide, ?_⟩
  decide +kernel
