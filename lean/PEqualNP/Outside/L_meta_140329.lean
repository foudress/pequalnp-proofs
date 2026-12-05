import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140329_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [7, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140329_aux

theorem PEqualNP.Outside.L_meta_140329 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740762024538160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_140329_aux.witness, PEqualNP.Outside.L_meta_140329_aux.basis, by decide, ?_⟩
  decide +kernel
