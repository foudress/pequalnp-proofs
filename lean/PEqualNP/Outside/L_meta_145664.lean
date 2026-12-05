import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145664_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.or, [10, 0]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145664_aux

theorem PEqualNP.Outside.L_meta_145664 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336333748207530 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_145664_aux.witness, PEqualNP.Outside.L_meta_145664_aux.basis, by decide, ?_⟩
  decide +kernel
