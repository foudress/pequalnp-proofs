import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143039_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [8, 6]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143039_aux

theorem PEqualNP.Outside.L_meta_143039 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17938111027774261248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143039_aux.witness, PEqualNP.Outside.L_meta_143039_aux.basis, by decide, ?_⟩
  decide +kernel
