import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141048_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 5]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141048_aux

theorem PEqualNP.Outside.L_meta_141048 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (262705969679564 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141048_aux.witness, PEqualNP.Outside.L_meta_141048_aux.basis, by decide, ?_⟩
  decide +kernel
