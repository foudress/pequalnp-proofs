import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165918_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [11, 9]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165918_aux

theorem PEqualNP.Outside.L_meta_165918 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216212550071154688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165918_aux.witness, PEqualNP.Outside.L_meta_165918_aux.basis, by decide, ?_⟩
  decide +kernel
