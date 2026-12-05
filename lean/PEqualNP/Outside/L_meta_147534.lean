import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147534_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147534_aux

theorem PEqualNP.Outside.L_meta_147534 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361634858298829546 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147534_aux.witness, PEqualNP.Outside.L_meta_147534_aux.basis, by decide, ?_⟩
  decide +kernel
