import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143109_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [8, 6]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143109_aux

theorem PEqualNP.Outside.L_meta_143109 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216923602029379584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143109_aux.witness, PEqualNP.Outside.L_meta_143109_aux.basis, by decide, ?_⟩
  decide +kernel
