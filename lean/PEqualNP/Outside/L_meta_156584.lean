import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156584_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.or, [12, 10]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156584_aux

theorem PEqualNP.Outside.L_meta_156584 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641736699297984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_156584_aux.witness, PEqualNP.Outside.L_meta_156584_aux.basis, by decide, ?_⟩
  decide +kernel
