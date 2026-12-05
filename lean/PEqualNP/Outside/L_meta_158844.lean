import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158844_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158844_aux

theorem PEqualNP.Outside.L_meta_158844 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084954903071459464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158844_aux.witness, PEqualNP.Outside.L_meta_158844_aux.basis, by decide, ?_⟩
  decide +kernel
