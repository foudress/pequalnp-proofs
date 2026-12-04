import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16939_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16939_aux

theorem PEqualNP.Outside.L_lib_16939 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5995235215473332224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16939_aux.witness, PEqualNP.Outside.L_lib_16939_aux.basis, by decide, ?_⟩
  decide +kernel
