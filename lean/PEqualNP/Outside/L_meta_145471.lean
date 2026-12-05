import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145471_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145471_aux

theorem PEqualNP.Outside.L_meta_145471 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (52982716625136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_145471_aux.witness, PEqualNP.Outside.L_meta_145471_aux.basis, by decide, ?_⟩
  decide +kernel
