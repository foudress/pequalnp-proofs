import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16708_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.and, [14, 1]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16708_aux

theorem PEqualNP.Outside.L_lib_16708 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6870466412393564296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16708_aux.witness, PEqualNP.Outside.L_lib_16708_aux.basis, by decide, ?_⟩
  decide +kernel
