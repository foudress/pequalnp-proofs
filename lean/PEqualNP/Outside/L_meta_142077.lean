import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142077_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142077_aux

theorem PEqualNP.Outside.L_meta_142077 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13310591803401961471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_142077_aux.witness, PEqualNP.Outside.L_meta_142077_aux.basis, by decide, ?_⟩
  decide +kernel
