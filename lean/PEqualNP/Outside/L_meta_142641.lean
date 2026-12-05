import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142641_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [7, 1]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142641_aux

theorem PEqualNP.Outside.L_meta_142641 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779286863052 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142641_aux.witness, PEqualNP.Outside.L_meta_142641_aux.basis, by decide, ?_⟩
  decide +kernel
