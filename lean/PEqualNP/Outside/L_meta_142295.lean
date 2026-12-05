import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142295_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [8, 5]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142295_aux

theorem PEqualNP.Outside.L_meta_142295 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229670568234319872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142295_aux.witness, PEqualNP.Outside.L_meta_142295_aux.basis, by decide, ?_⟩
  decide +kernel
