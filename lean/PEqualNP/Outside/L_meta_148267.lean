import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148267_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148267_aux

theorem PEqualNP.Outside.L_meta_148267 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592571150143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148267_aux.witness, PEqualNP.Outside.L_meta_148267_aux.basis, by decide, ?_⟩
  decide +kernel
