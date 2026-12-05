import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143284_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [3, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143284_aux

theorem PEqualNP.Outside.L_meta_143284 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17293998490963148800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143284_aux.witness, PEqualNP.Outside.L_meta_143284_aux.basis, by decide, ?_⟩
  decide +kernel
