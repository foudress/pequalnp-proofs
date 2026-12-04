import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16501_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [15, 14]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16501_aux

theorem PEqualNP.Outside.L_lib_16501 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297917469644816383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16501_aux.witness, PEqualNP.Outside.L_lib_16501_aux.basis, by decide, ?_⟩
  decide +kernel
