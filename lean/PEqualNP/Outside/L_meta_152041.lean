import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152041_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.and, [7, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152041_aux

theorem PEqualNP.Outside.L_meta_152041 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14916149568244482048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_152041_aux.witness, PEqualNP.Outside.L_meta_152041_aux.basis, by decide, ?_⟩
  decide +kernel
