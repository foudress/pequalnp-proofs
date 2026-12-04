import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16788_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.or, [2, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16788_aux

theorem PEqualNP.Outside.L_lib_16788 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295002907680550961 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16788_aux.witness, PEqualNP.Outside.L_lib_16788_aux.basis, by decide, ?_⟩
  decide +kernel
