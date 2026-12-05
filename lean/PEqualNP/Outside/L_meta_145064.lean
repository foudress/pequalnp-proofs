import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145064_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.not, [2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [9, 4]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145064_aux

theorem PEqualNP.Outside.L_meta_145064 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446602786465349503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145064_aux.witness, PEqualNP.Outside.L_meta_145064_aux.basis, by decide, ?_⟩
  decide +kernel
