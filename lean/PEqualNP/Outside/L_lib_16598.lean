import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16598_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [1, 14]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16598_aux

theorem PEqualNP.Outside.L_lib_16598 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1139145500871503596 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16598_aux.witness, PEqualNP.Outside.L_lib_16598_aux.basis, by decide, ?_⟩
  decide +kernel
