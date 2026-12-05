import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156628_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156628_aux

theorem PEqualNP.Outside.L_meta_156628 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757676734803673093 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_156628_aux.witness, PEqualNP.Outside.L_meta_156628_aux.basis, by decide, ?_⟩
  decide +kernel
