import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143026_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [8, 4]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143026_aux

theorem PEqualNP.Outside.L_meta_143026 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641735351173120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143026_aux.witness, PEqualNP.Outside.L_meta_143026_aux.basis, by decide, ?_⟩
  decide +kernel
