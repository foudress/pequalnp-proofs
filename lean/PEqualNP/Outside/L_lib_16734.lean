import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16734_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [11, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [15, 14]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16734_aux

theorem PEqualNP.Outside.L_lib_16734 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (68385165088050376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16734_aux.witness, PEqualNP.Outside.L_lib_16734_aux.basis, by decide, ?_⟩
  decide +kernel
