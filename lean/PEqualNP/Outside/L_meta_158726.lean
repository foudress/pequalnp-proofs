import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158726_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.and, [9, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158726_aux

theorem PEqualNP.Outside.L_meta_158726 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727515552661744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158726_aux.witness, PEqualNP.Outside.L_meta_158726_aux.basis, by decide, ?_⟩
  decide +kernel
