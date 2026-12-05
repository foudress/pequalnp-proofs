import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165893_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [11, 8]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165893_aux

theorem PEqualNP.Outside.L_meta_165893 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18384312854282139426 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165893_aux.witness, PEqualNP.Outside.L_meta_165893_aux.basis, by decide, ?_⟩
  decide +kernel
