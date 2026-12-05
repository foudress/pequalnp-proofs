import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148413_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.and, [10, 3]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148413_aux

theorem PEqualNP.Outside.L_meta_148413 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249940522713513984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148413_aux.witness, PEqualNP.Outside.L_meta_148413_aux.basis, by decide, ?_⟩
  decide +kernel
