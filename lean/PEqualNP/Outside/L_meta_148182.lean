import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148182_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148182_aux

theorem PEqualNP.Outside.L_meta_148182 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152657617784344495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148182_aux.witness, PEqualNP.Outside.L_meta_148182_aux.basis, by decide, ?_⟩
  decide +kernel
