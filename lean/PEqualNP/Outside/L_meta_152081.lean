import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152081_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.and, [11, 8]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152081_aux

theorem PEqualNP.Outside.L_meta_152081 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085032170745811152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_152081_aux.witness, PEqualNP.Outside.L_meta_152081_aux.basis, by decide, ?_⟩
  decide +kernel
