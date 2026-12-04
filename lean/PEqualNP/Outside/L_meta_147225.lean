import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147225_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147225_aux

theorem PEqualNP.Outside.L_meta_147225 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348814738633473 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147225_aux.witness, PEqualNP.Outside.L_meta_147225_aux.basis, by decide, ?_⟩
  decide +kernel
