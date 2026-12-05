import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141120_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [1, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141120_aux

theorem PEqualNP.Outside.L_meta_141120 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958926089907950 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_141120_aux.witness, PEqualNP.Outside.L_meta_141120_aux.basis, by decide, ?_⟩
  decide +kernel
