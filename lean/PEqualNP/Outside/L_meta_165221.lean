import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165221_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [11, 8]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165221_aux

theorem PEqualNP.Outside.L_meta_165221 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18370463190795480576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165221_aux.witness, PEqualNP.Outside.L_meta_165221_aux.basis, by decide, ?_⟩
  decide +kernel
