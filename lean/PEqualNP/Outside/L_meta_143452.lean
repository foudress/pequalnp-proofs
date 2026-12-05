import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143452_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [8, 0]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143452_aux

theorem PEqualNP.Outside.L_meta_143452 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297266423929023136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143452_aux.witness, PEqualNP.Outside.L_meta_143452_aux.basis, by decide, ?_⟩
  decide +kernel
