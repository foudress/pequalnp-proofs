import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170347_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170347_aux

theorem PEqualNP.Outside.L_meta_170347 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442520850978592000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_170347_aux.witness, PEqualNP.Outside.L_meta_170347_aux.basis, by decide, ?_⟩
  decide +kernel
