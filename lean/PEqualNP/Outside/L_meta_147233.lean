import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147233_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147233_aux

theorem PEqualNP.Outside.L_meta_147233 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12259361135655911424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_147233_aux.witness, PEqualNP.Outside.L_meta_147233_aux.basis, by decide, ?_⟩
  decide +kernel
