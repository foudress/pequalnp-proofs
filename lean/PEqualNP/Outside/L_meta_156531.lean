import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156531_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.or, [10, 1]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156531_aux

theorem PEqualNP.Outside.L_meta_156531 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446689987186388718 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_156531_aux.witness, PEqualNP.Outside.L_meta_156531_aux.basis, by decide, ?_⟩
  decide +kernel
