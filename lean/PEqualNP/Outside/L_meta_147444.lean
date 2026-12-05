import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147444_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 0]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147444_aux

theorem PEqualNP.Outside.L_meta_147444 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085042131566592000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147444_aux.witness, PEqualNP.Outside.L_meta_147444_aux.basis, by decide, ?_⟩
  decide +kernel
