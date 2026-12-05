import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145078_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [4, 7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145078_aux

theorem PEqualNP.Outside.L_meta_145078 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603024400384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_145078_aux.witness, PEqualNP.Outside.L_meta_145078_aux.basis, by decide, ?_⟩
  decide +kernel
