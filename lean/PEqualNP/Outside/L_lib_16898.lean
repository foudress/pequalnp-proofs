import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16898_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16898_aux

theorem PEqualNP.Outside.L_lib_16898 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14772369366109244809 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16898_aux.witness, PEqualNP.Outside.L_lib_16898_aux.basis, by decide, ?_⟩
  decide +kernel
