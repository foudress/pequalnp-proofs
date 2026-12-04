import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17304_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17304_aux

theorem PEqualNP.Outside.L_lib_17304 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16354389348889591550 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17304_aux.witness, PEqualNP.Outside.L_lib_17304_aux.basis, by decide, ?_⟩
  decide +kernel
