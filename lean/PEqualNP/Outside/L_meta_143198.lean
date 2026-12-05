import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143198_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 0]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143198_aux

theorem PEqualNP.Outside.L_meta_143198 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297817657212313600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143198_aux.witness, PEqualNP.Outside.L_meta_143198_aux.basis, by decide, ?_⟩
  decide +kernel
