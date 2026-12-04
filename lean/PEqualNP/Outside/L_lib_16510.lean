import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16510_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.and, [15, 13]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16510_aux

theorem PEqualNP.Outside.L_lib_16510 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16861688113963925525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16510_aux.witness, PEqualNP.Outside.L_lib_16510_aux.basis, by decide, ?_⟩
  decide +kernel
