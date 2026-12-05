import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140399_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 7]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140399_aux

theorem PEqualNP.Outside.L_meta_140399 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2350879008182239232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_140399_aux.witness, PEqualNP.Outside.L_meta_140399_aux.basis, by decide, ?_⟩
  decide +kernel
