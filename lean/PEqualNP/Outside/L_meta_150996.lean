import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150996_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.or, [10, 7]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150996_aux

theorem PEqualNP.Outside.L_meta_150996 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17867926658365825184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150996_aux.witness, PEqualNP.Outside.L_meta_150996_aux.basis, by decide, ?_⟩
  decide +kernel
