import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141305_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [8, 4]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141305_aux

theorem PEqualNP.Outside.L_meta_141305 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446612720724716202 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141305_aux.witness, PEqualNP.Outside.L_meta_141305_aux.basis, by decide, ?_⟩
  decide +kernel
