import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142108_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [7, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142108_aux

theorem PEqualNP.Outside.L_meta_142108 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868082074056133632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142108_aux.witness, PEqualNP.Outside.L_meta_142108_aux.basis, by decide, ?_⟩
  decide +kernel
