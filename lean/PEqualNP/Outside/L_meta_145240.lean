import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145240_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [7, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145240_aux

theorem PEqualNP.Outside.L_meta_145240 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9799982325021278208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_145240_aux.witness, PEqualNP.Outside.L_meta_145240_aux.basis, by decide, ?_⟩
  decide +kernel
