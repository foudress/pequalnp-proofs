import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147180_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147180_aux

theorem PEqualNP.Outside.L_meta_147180 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18764998456115 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  refine ⟨PEqualNP.Outside.L_meta_147180_aux.witness, PEqualNP.Outside.L_meta_147180_aux.basis, by decide, ?_⟩
  decide +kernel
