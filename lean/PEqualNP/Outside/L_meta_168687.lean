import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168687_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168687_aux

theorem PEqualNP.Outside.L_meta_168687 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1121131389598502671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168687_aux.witness, PEqualNP.Outside.L_meta_168687_aux.basis, by decide, ?_⟩
  decide +kernel
