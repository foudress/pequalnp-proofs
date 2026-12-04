import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142708_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [7, 5]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142708_aux

theorem PEqualNP.Outside.L_meta_142708 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744004990074880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142708_aux.witness, PEqualNP.Outside.L_meta_142708_aux.basis, by decide, ?_⟩
  decide +kernel
