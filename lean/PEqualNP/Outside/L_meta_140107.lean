import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140107_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 2]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140107_aux

theorem PEqualNP.Outside.L_meta_140107 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361922960410145009 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140107_aux.witness, PEqualNP.Outside.L_meta_140107_aux.basis, by decide, ?_⟩
  decide +kernel
