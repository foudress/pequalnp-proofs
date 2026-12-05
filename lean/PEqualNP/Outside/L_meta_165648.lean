import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165648_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.and, [10, 7]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165648_aux

theorem PEqualNP.Outside.L_meta_165648 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17194968231431949440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165648_aux.witness, PEqualNP.Outside.L_meta_165648_aux.basis, by decide, ?_⟩
  decide +kernel
