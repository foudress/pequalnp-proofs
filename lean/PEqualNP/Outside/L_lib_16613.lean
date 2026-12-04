import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16613_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 6]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16613_aux

theorem PEqualNP.Outside.L_lib_16613 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1151901144931130460 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16613_aux.witness, PEqualNP.Outside.L_lib_16613_aux.basis, by decide, ?_⟩
  decide +kernel
