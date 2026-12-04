import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141782_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [2, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141782_aux

theorem PEqualNP.Outside.L_meta_141782 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361606159327350992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141782_aux.witness, PEqualNP.Outside.L_meta_141782_aux.basis, by decide, ?_⟩
  decide +kernel
