import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16538_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.and, [12, 0]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [14, 8]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16538_aux

theorem PEqualNP.Outside.L_lib_16538 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148891511997131328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16538_aux.witness, PEqualNP.Outside.L_lib_16538_aux.basis, by decide, ?_⟩
  decide +kernel
