import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147161_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [9, 6]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147161_aux

theorem PEqualNP.Outside.L_meta_147161 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374273651693226120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147161_aux.witness, PEqualNP.Outside.L_meta_147161_aux.basis, by decide, ?_⟩
  decide +kernel
