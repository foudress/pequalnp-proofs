import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164836_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164836_aux

theorem PEqualNP.Outside.L_meta_164836 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987178194924330461 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_164836_aux.witness, PEqualNP.Outside.L_meta_164836_aux.basis, by decide, ?_⟩
  decide +kernel
