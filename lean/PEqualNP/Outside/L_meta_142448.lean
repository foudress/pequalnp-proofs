import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142448_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142448_aux

theorem PEqualNP.Outside.L_meta_142448 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (104862973976415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_142448_aux.witness, PEqualNP.Outside.L_meta_142448_aux.basis, by decide, ?_⟩
  decide +kernel
