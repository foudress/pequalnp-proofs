import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143063_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [8, 3]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143063_aux

theorem PEqualNP.Outside.L_meta_143063 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18392700053530672896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143063_aux.witness, PEqualNP.Outside.L_meta_143063_aux.basis, by decide, ?_⟩
  decide +kernel
