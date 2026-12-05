import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148510_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [9, 5]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148510_aux

theorem PEqualNP.Outside.L_meta_148510 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073441112063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148510_aux.witness, PEqualNP.Outside.L_meta_148510_aux.basis, by decide, ?_⟩
  decide +kernel
