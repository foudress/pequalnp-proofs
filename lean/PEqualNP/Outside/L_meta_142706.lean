import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142706_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [3, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142706_aux

theorem PEqualNP.Outside.L_meta_142706 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743562600644488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142706_aux.witness, PEqualNP.Outside.L_meta_142706_aux.basis, by decide, ?_⟩
  decide +kernel
