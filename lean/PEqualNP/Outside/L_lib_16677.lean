import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16677_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.and, [14, 5]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [16, 13]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16677_aux

theorem PEqualNP.Outside.L_lib_16677 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1107024337324539648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16677_aux.witness, PEqualNP.Outside.L_lib_16677_aux.basis, by decide, ?_⟩
  decide +kernel
