import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142302_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [2, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142302_aux

theorem PEqualNP.Outside.L_meta_142302 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361647000171378165 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142302_aux.witness, PEqualNP.Outside.L_meta_142302_aux.basis, by decide, ?_⟩
  decide +kernel
