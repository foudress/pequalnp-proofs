import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16574_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16574_aux

theorem PEqualNP.Outside.L_lib_16574 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3745918111606115340 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16574_aux.witness, PEqualNP.Outside.L_lib_16574_aux.basis, by decide, ?_⟩
  decide +kernel
