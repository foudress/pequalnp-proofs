import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16833_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.or, [15, 14]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16833_aux

theorem PEqualNP.Outside.L_lib_16833 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365018150134718469 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16833_aux.witness, PEqualNP.Outside.L_lib_16833_aux.basis, by decide, ?_⟩
  decide +kernel
