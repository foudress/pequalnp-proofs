import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148095_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [0, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148095_aux

theorem PEqualNP.Outside.L_meta_148095 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263506551089320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148095_aux.witness, PEqualNP.Outside.L_meta_148095_aux.basis, by decide, ?_⟩
  decide +kernel
