import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16846_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [12, 6]⟩,
    ⟨.or, [11, 3]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [15, 14]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16846_aux

theorem PEqualNP.Outside.L_lib_16846 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (225799155927285504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16846_aux.witness, PEqualNP.Outside.L_lib_16846_aux.basis, by decide, ?_⟩
  decide +kernel
