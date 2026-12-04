import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16646_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [13, 4]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [10, 15]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16646_aux

theorem PEqualNP.Outside.L_lib_16646 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18437172829165058063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16646_aux.witness, PEqualNP.Outside.L_lib_16646_aux.basis, by decide, ?_⟩
  decide +kernel
