import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158408_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158408_aux

theorem PEqualNP.Outside.L_meta_158408 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4665729213955833856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158408_aux.witness, PEqualNP.Outside.L_meta_158408_aux.basis, by decide, ?_⟩
  decide +kernel
