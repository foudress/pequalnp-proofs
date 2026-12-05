import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165927_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.and, [11, 0]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165927_aux

theorem PEqualNP.Outside.L_meta_165927 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288259087233755776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165927_aux.witness, PEqualNP.Outside.L_meta_165927_aux.basis, by decide, ?_⟩
  decide +kernel
