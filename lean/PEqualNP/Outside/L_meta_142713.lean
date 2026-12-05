import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142713_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142713_aux

theorem PEqualNP.Outside.L_meta_142713 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (50791175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_142713_aux.witness, PEqualNP.Outside.L_meta_142713_aux.basis, by decide, ?_⟩
  decide +kernel
