import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148916_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148916_aux

theorem PEqualNP.Outside.L_meta_148916 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641954395160576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_148916_aux.witness, PEqualNP.Outside.L_meta_148916_aux.basis, by decide, ?_⟩
  decide +kernel
