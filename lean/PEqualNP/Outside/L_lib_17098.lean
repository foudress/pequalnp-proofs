import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17098_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.or, [14, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17098_aux

theorem PEqualNP.Outside.L_lib_17098 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230514185357208111 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17098_aux.witness, PEqualNP.Outside.L_lib_17098_aux.basis, by decide, ?_⟩
  decide +kernel
