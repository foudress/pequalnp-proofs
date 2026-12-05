import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158843_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 8]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158843_aux

theorem PEqualNP.Outside.L_meta_158843 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302626686040006143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158843_aux.witness, PEqualNP.Outside.L_meta_158843_aux.basis, by decide, ?_⟩
  decide +kernel
