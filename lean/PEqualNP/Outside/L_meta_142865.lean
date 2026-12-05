import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142865_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [8, 2]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142865_aux

theorem PEqualNP.Outside.L_meta_142865 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17356872967927103488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142865_aux.witness, PEqualNP.Outside.L_meta_142865_aux.basis, by decide, ?_⟩
  decide +kernel
