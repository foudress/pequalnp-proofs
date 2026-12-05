import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144130_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.or, [10, 1]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144130_aux

theorem PEqualNP.Outside.L_meta_144130 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14770906057849752780 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144130_aux.witness, PEqualNP.Outside.L_meta_144130_aux.basis, by decide, ?_⟩
  decide +kernel
