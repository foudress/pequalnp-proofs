import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168113_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168113_aux

theorem PEqualNP.Outside.L_meta_168113 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446686903349332992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168113_aux.witness, PEqualNP.Outside.L_meta_168113_aux.basis, by decide, ?_⟩
  decide +kernel
