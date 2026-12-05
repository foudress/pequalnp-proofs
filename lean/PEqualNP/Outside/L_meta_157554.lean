import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157554_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [12, 6]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157554_aux

theorem PEqualNP.Outside.L_meta_157554 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086439567811932405 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_157554_aux.witness, PEqualNP.Outside.L_meta_157554_aux.basis, by decide, ?_⟩
  decide +kernel
