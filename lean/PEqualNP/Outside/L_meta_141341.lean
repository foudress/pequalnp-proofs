import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141341_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [7, 4]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141341_aux

theorem PEqualNP.Outside.L_meta_141341 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084767256522915840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141341_aux.witness, PEqualNP.Outside.L_meta_141341_aux.basis, by decide, ?_⟩
  decide +kernel
