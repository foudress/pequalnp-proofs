import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17299_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [12, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17299_aux

theorem PEqualNP.Outside.L_lib_17299 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16915592506178012431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17299_aux.witness, PEqualNP.Outside.L_lib_17299_aux.basis, by decide, ?_⟩
  decide +kernel
