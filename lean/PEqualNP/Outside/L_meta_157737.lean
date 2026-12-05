import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157737_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [10, 4]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157737_aux

theorem PEqualNP.Outside.L_meta_157737 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462601595453440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_157737_aux.witness, PEqualNP.Outside.L_meta_157737_aux.basis, by decide, ?_⟩
  decide +kernel
