import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158288_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.and, [11, 9]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158288_aux

theorem PEqualNP.Outside.L_meta_158288 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170082409611264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158288_aux.witness, PEqualNP.Outside.L_meta_158288_aux.basis, by decide, ?_⟩
  decide +kernel
