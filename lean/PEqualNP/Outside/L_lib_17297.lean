import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17297_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [11, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [12, 7]⟩,
    ⟨.or, [13, 4]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17297_aux

theorem PEqualNP.Outside.L_lib_17297 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757320720652436224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17297_aux.witness, PEqualNP.Outside.L_lib_17297_aux.basis, by decide, ?_⟩
  decide +kernel
