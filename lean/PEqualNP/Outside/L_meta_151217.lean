import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151217_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151217_aux

theorem PEqualNP.Outside.L_meta_151217 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (48038397451348650 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_151217_aux.witness, PEqualNP.Outside.L_meta_151217_aux.basis, by decide, ?_⟩
  decide +kernel
