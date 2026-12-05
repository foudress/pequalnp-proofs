import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157304_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157304_aux

theorem PEqualNP.Outside.L_meta_157304 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557361568026656819 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_157304_aux.witness, PEqualNP.Outside.L_meta_157304_aux.basis, by decide, ?_⟩
  decide +kernel
