import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16694_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [12, 4]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [13, 2]⟩,
    ⟨.and, [15, 11]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16694_aux

theorem PEqualNP.Outside.L_lib_16694 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9165810370616701176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16694_aux.witness, PEqualNP.Outside.L_lib_16694_aux.basis, by decide, ?_⟩
  decide +kernel
