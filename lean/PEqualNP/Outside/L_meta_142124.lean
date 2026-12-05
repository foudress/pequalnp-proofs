import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142124_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142124_aux

theorem PEqualNP.Outside.L_meta_142124 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348814740796160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_142124_aux.witness, PEqualNP.Outside.L_meta_142124_aux.basis, by decide, ?_⟩
  decide +kernel
