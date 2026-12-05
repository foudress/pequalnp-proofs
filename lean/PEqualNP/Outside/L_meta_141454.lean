import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141454_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [7, 0]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141454_aux

theorem PEqualNP.Outside.L_meta_141454 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382473031840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141454_aux.witness, PEqualNP.Outside.L_meta_141454_aux.basis, by decide, ?_⟩
  decide +kernel
