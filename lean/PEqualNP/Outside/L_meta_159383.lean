import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159383_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [11, 3]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159383_aux

theorem PEqualNP.Outside.L_meta_159383 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17510051430587708160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159383_aux.witness, PEqualNP.Outside.L_meta_159383_aux.basis, by decide, ?_⟩
  decide +kernel
