import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16545_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 13]⟩,
    ⟨.or, [14, 2]⟩,
    ⟨.and, [12, 15]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16545_aux

theorem PEqualNP.Outside.L_lib_16545 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17364467268150377018 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16545_aux.witness, PEqualNP.Outside.L_lib_16545_aux.basis, by decide, ?_⟩
  decide +kernel
