import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16842_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [12, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.and, [15, 11]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16842_aux

theorem PEqualNP.Outside.L_lib_16842 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18228372753671205667 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16842_aux.witness, PEqualNP.Outside.L_lib_16842_aux.basis, by decide, ?_⟩
  decide +kernel
