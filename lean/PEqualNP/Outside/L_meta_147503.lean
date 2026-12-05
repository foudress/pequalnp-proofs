import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147503_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147503_aux

theorem PEqualNP.Outside.L_meta_147503 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914689804861436 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147503_aux.witness, PEqualNP.Outside.L_meta_147503_aux.basis, by decide, ?_⟩
  decide +kernel
