import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149161_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [9, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149161_aux

theorem PEqualNP.Outside.L_meta_149161 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557430891173691584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_149161_aux.witness, PEqualNP.Outside.L_meta_149161_aux.basis, by decide, ?_⟩
  decide +kernel
