import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17043_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [12, 0]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [16, 13]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17043_aux

theorem PEqualNP.Outside.L_lib_17043 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432383114682239499 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17043_aux.witness, PEqualNP.Outside.L_lib_17043_aux.basis, by decide, ?_⟩
  decide +kernel
