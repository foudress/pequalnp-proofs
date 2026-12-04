import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16577_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [11, 5]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 1]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16577_aux

theorem PEqualNP.Outside.L_lib_16577 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757729582236954833 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16577_aux.witness, PEqualNP.Outside.L_lib_16577_aux.basis, by decide, ?_⟩
  decide +kernel
