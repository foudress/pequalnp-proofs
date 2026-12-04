import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16653_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.and, [7, 14]⟩,
    ⟨.and, [13, 0]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16653_aux

theorem PEqualNP.Outside.L_lib_16653 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12948834825531346090 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16653_aux.witness, PEqualNP.Outside.L_lib_16653_aux.basis, by decide, ?_⟩
  decide +kernel
