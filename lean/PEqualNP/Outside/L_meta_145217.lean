import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145217_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [2, 2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [0, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145217_aux

theorem PEqualNP.Outside.L_meta_145217 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12320347724212513530 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145217_aux.witness, PEqualNP.Outside.L_meta_145217_aux.basis, by decide, ?_⟩
  decide +kernel
