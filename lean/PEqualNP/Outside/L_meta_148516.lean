import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148516_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 3]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148516_aux

theorem PEqualNP.Outside.L_meta_148516 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374742559042846464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_148516_aux.witness, PEqualNP.Outside.L_meta_148516_aux.basis, by decide, ?_⟩
  decide +kernel
