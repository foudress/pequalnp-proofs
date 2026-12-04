import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147162_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147162_aux

theorem PEqualNP.Outside.L_meta_147162 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361470388505498965 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_147162_aux.witness, PEqualNP.Outside.L_meta_147162_aux.basis, by decide, ?_⟩
  decide +kernel
