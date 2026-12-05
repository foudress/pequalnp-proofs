import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142279_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [8, 0]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142279_aux

theorem PEqualNP.Outside.L_meta_142279 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288822045777242762 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142279_aux.witness, PEqualNP.Outside.L_meta_142279_aux.basis, by decide, ?_⟩
  decide +kernel
