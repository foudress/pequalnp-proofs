import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145305_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [4, 7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145305_aux

theorem PEqualNP.Outside.L_meta_145305 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463333172183210 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145305_aux.witness, PEqualNP.Outside.L_meta_145305_aux.basis, by decide, ?_⟩
  decide +kernel
