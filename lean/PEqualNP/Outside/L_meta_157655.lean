import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157655_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [11, 8]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157655_aux

theorem PEqualNP.Outside.L_meta_157655 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1130122761900851370 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_157655_aux.witness, PEqualNP.Outside.L_meta_157655_aux.basis, by decide, ?_⟩
  decide +kernel
