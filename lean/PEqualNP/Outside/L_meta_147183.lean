import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147183_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [1, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147183_aux

theorem PEqualNP.Outside.L_meta_147183 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757389984747784192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_147183_aux.witness, PEqualNP.Outside.L_meta_147183_aux.basis, by decide, ?_⟩
  decide +kernel
