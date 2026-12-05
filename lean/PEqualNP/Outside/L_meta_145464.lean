import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145464_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [10, 3]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145464_aux

theorem PEqualNP.Outside.L_meta_145464 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18435765797996003152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_145464_aux.witness, PEqualNP.Outside.L_meta_145464_aux.basis, by decide, ?_⟩
  decide +kernel
