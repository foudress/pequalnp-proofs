import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147411_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147411_aux

theorem PEqualNP.Outside.L_meta_147411 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592369823503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  refine ⟨PEqualNP.Outside.L_meta_147411_aux.witness, PEqualNP.Outside.L_meta_147411_aux.basis, by decide, ?_⟩
  decide +kernel
