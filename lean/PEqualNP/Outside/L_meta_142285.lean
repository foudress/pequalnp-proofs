import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142285_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 7]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142285_aux

theorem PEqualNP.Outside.L_meta_142285 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18157383382424616959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142285_aux.witness, PEqualNP.Outside.L_meta_142285_aux.basis, by decide, ?_⟩
  decide +kernel
