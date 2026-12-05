import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156047_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156047_aux

theorem PEqualNP.Outside.L_meta_156047 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446519773337432883 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_156047_aux.witness, PEqualNP.Outside.L_meta_156047_aux.basis, by decide, ?_⟩
  decide +kernel
