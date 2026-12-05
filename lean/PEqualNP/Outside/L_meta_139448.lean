import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139448_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139448_aux

theorem PEqualNP.Outside.L_meta_139448 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321755120571230975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_139448_aux.witness, PEqualNP.Outside.L_meta_139448_aux.basis, by decide, ?_⟩
  decide +kernel
