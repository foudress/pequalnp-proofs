import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142715_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142715_aux

theorem PEqualNP.Outside.L_meta_142715 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1224997791198098176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142715_aux.witness, PEqualNP.Outside.L_meta_142715_aux.basis, by decide, ?_⟩
  decide +kernel
