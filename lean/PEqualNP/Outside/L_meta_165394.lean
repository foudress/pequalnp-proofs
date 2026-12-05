import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165394_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165394_aux

theorem PEqualNP.Outside.L_meta_165394 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868346988987219196 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165394_aux.witness, PEqualNP.Outside.L_meta_165394_aux.basis, by decide, ?_⟩
  decide +kernel
