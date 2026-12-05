import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145136_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [7, 1]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145136_aux

theorem PEqualNP.Outside.L_meta_145136 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14450019894223751304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_145136_aux.witness, PEqualNP.Outside.L_meta_145136_aux.basis, by decide, ?_⟩
  decide +kernel
