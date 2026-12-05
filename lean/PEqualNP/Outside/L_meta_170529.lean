import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170529_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170529_aux

theorem PEqualNP.Outside.L_meta_170529 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872316419617283967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_170529_aux.witness, PEqualNP.Outside.L_meta_170529_aux.basis, by decide, ?_⟩
  decide +kernel
