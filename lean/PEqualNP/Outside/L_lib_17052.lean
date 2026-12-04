import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17052_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [15, 4]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17052_aux

theorem PEqualNP.Outside.L_lib_17052 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18419806449545825484 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17052_aux.witness, PEqualNP.Outside.L_lib_17052_aux.basis, by decide, ?_⟩
  decide +kernel
