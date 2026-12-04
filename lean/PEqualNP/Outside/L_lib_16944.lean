import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16944_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [12, 6]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16944_aux

theorem PEqualNP.Outside.L_lib_16944 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6867513267326305504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16944_aux.witness, PEqualNP.Outside.L_lib_16944_aux.basis, by decide, ?_⟩
  decide +kernel
