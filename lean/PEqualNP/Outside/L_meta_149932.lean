import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149932_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [9, 0]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149932_aux

theorem PEqualNP.Outside.L_meta_149932 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9982932813588627584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149932_aux.witness, PEqualNP.Outside.L_meta_149932_aux.basis, by decide, ?_⟩
  decide +kernel
