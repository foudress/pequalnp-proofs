import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149009_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149009_aux

theorem PEqualNP.Outside.L_meta_149009 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17197820544950004904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149009_aux.witness, PEqualNP.Outside.L_meta_149009_aux.basis, by decide, ?_⟩
  decide +kernel
