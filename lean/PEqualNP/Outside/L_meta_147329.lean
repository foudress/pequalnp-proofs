import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147329_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.and, [10, 2]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147329_aux

theorem PEqualNP.Outside.L_meta_147329 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361640450346229760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147329_aux.witness, PEqualNP.Outside.L_meta_147329_aux.basis, by decide, ?_⟩
  decide +kernel
