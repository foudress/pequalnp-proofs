import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17138_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17138_aux

theorem PEqualNP.Outside.L_lib_17138 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14911078251520548783 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17138_aux.witness, PEqualNP.Outside.L_lib_17138_aux.basis, by decide, ?_⟩
  decide +kernel
