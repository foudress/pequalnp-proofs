import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16648_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [15, 9]⟩,
    ⟨.and, [12, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16648_aux

theorem PEqualNP.Outside.L_lib_16648 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14753885105604788229 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16648_aux.witness, PEqualNP.Outside.L_lib_16648_aux.basis, by decide, ?_⟩
  decide +kernel
