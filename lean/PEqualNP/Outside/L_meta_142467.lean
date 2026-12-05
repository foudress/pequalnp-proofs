import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142467_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [1, 1]⟩,
    ⟨.and, [7, 7]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [10, 6]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142467_aux

theorem PEqualNP.Outside.L_meta_142467 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072888504079 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_142467_aux.witness, PEqualNP.Outside.L_meta_142467_aux.basis, by decide, ?_⟩
  decide +kernel
