import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142299_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [8, 3]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142299_aux

theorem PEqualNP.Outside.L_meta_142299 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18420003405454966656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142299_aux.witness, PEqualNP.Outside.L_meta_142299_aux.basis, by decide, ?_⟩
  decide +kernel
