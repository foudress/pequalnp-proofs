import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142923_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.and, [3, 3]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [9, 0]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142923_aux

theorem PEqualNP.Outside.L_meta_142923 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297817657212272640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142923_aux.witness, PEqualNP.Outside.L_meta_142923_aux.basis, by decide, ?_⟩
  decide +kernel
