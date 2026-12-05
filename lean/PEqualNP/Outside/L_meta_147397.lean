import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147397_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147397_aux

theorem PEqualNP.Outside.L_meta_147397 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2936057600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147397_aux.witness, PEqualNP.Outside.L_meta_147397_aux.basis, by decide, ?_⟩
  decide +kernel
