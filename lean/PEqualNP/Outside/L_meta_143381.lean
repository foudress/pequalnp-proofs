import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143381_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [6, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143381_aux

theorem PEqualNP.Outside.L_meta_143381 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529215046068469760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143381_aux.witness, PEqualNP.Outside.L_meta_143381_aux.basis, by decide, ?_⟩
  decide +kernel
