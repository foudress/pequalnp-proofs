import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16819_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16819_aux

theorem PEqualNP.Outside.L_lib_16819 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17220301013466333317 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16819_aux.witness, PEqualNP.Outside.L_lib_16819_aux.basis, by decide, ?_⟩
  decide +kernel
